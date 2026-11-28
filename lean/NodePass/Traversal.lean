import NodePass.Leaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Ohlc.NodePass
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier

def priority {n : Nat} (N : Nat) (rs : Vector Nat n) : Ref n → Nat
  | .inl k => keyPriority (fun i => rs[i]) k
  | .inr (s,_,_) => 2*N+3+s

def joinFields {n : Nat} (rank : Ref n → Nat) (key l r : Ref n) (v a b : Node n (Ref n)) : Prop :=
  rank l<rank key ∧ rank r<rank key ∧ a.start=v.start ∧ a.finish=b.start ∧
    b.finish=v.finish ∧ v.count=a.count+b.count ∧ v.gain=a.gain+b.gain

instance {n : Nat} (rank : Ref n → Nat) (key l r : Ref n) (v a b : Node n (Ref n)) :
    Decidable (joinFields rank key l r v a b) := by unfold joinFields; infer_instance

def joinCheck {n : Nat} (rank : Ref n → Nat) (key l r : Ref n)
    (v : Node n (Ref n)) (a b : Cell n) : Bool :=
  match a,b with
  | some x,some y => decide (joinFields rank key l r v x y)
  | _,_ => false

theorem join_check_iff {n : Nat} (rank : Ref n → Nat) (key l r : Ref n)
    (v : Node n (Ref n)) (a b : Cell n) :
    joinCheck rank key l r v a b=true ↔
      match a,b with
      | some x,some y => joinFields rank key l r v x y
      | _,_ => False := by
  cases a <;> cases b <;> simp only [joinCheck,Bool.false_eq_true,decide_eq_true_eq]

def localWork {n : Nat} (N w d : Nat) (rs : Vector Nat n) (cells : List (Cell n))
    (leaf : Code → Node n (Ref n) → BitWork Bool) (key : Ref n)
    (v : Node n (Ref n)) (instruction : Instruction (Ref n)) : BitWork Bool :=
  let F := fee (parserWidth w)
  match instruction with
  | .empty => ⟨decide (v.start=v.finish ∧ v.count=0 ∧ v.gain=0),64*F⟩
  | .edge e => let r := leaf e v; ⟨r.value,r.bitOperations+32*F⟩
  | .join l r =>
    let p := lookupWork w d cells l
    let q := lookupWork w d cells r
    let value := joinCheck (priority N rs) key l r v p.value.join q.value.join
    ⟨value,p.bitOperations+q.bitOperations+256*F⟩

theorem priority_matches (I : Instance) (rs : Vector Nat (Bridge.vertices I).length)
    (ok : ∀ i : Bridge.Index I,rs[i]=zeroRank I i) :
    priority (N I) rs=refPriority I := by
  have h : (fun i : Bridge.Index I => rs[i])=zeroRank I := funext ok
  funext key
  cases key with
  | inl k => simp only [priority,refPriority,h]
  | inr p => rcases p with ⟨s,i,j⟩; rfl

def LocalSpec {n : Nat} (rank : Ref n → Nat) (lookup : Ref n → Cell n)
    (leaf : Code → Node n (Ref n) → Prop) (key : Ref n) (v : Node n (Ref n)) (instruction : Instruction (Ref n)) : Prop :=
  match instruction with
  | .empty => v.start=v.finish ∧ v.count=0 ∧ v.gain=0
  | .edge e => leaf e v
  | .join l r => match lookup l,lookup r with
      | some x,some y => joinFields rank key l r v x y
      | _,_ => False

attribute [local irreducible] lookupWork decodedLookup decodedNode checkNode Bridge.vertices

theorem local_work_spec {n : Nat} (N w d : Nat) (rs : Vector Nat n)
    (cells : List (Cell n)) (leaf : Code → Node n (Ref n) → BitWork Bool)
    (p : Code → Node n (Ref n) → Prop)
    (ok : ∀ e v,(leaf e v).value=true ↔ p e v) (key : Ref n) (v : Node n (Ref n)) (instruction : Instruction (Ref n)) :
    (localWork N w d rs cells leaf key v instruction).value=true ↔
      LocalSpec (priority N rs) (decodedNode d cells) p key v instruction := by
  cases instruction with
  | empty =>
    exact (decide_eq_true_iff : decide (v.start=v.finish ∧ v.count=0 ∧ v.gain=0)=true ↔ _)
  | edge e => exact ok e v
  | join l r =>
    have left := congrArg Option.join (lookup_work_value w d cells l)
    have right := congrArg Option.join (lookup_work_value w d cells r)
    have eq : joinCheck (priority N rs) key l r v (lookupWork w d cells l).value.join
        (lookupWork w d cells r).value.join =
        joinCheck (priority N rs) key l r v (decodedNode d cells l) (decodedNode d cells r) := by
      unfold decodedNode
      rw [left,right]
    exact (Iff.of_eq (congrArg (·=true) eq)).trans
      (join_check_iff (priority N rs) key l r v (decodedNode d cells l) (decodedNode d cells r))

theorem local_work_value (I : Instance) (c : Component) (pad neg : Bool)
    (w d : Nat) (rs : Vector Nat (Bridge.vertices I).length)
    (ranks : ∀ i : Bridge.Index I,rs[i]=zeroRank I i)
    (cells : List (Cell (Bridge.vertices I).length))
    (leaf : Code → Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length) → BitWork Bool)
    (leg : ∀ (e : Code) (v : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length)),
      (leaf e v).value=true ↔ Bridge.Legal I c pad e ∧
        source I e=Bridge.decode I v.start ∧ target I e=Bridge.decode I v.finish ∧
        resource e=v.count ∧ v.gain=Bridge.sign neg (weight I e))
    (key : Ref (Bridge.vertices I).length) (v : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length)) :
    (localWork (N I) w d rs cells leaf key v v.instruction).value=
      checkNode I c pad neg (refPriority I) (decodedNode d cells) key v := by
  have h := local_work_spec (N I) w d rs cells leaf _ leg key v v.instruction
  rw [priority_matches I rs ranks] at h
  have same : LocalSpec (refPriority I) (decodedNode d cells)
      (fun e node => Bridge.Legal I c pad e ∧
        source I e=Bridge.decode I node.start ∧ target I e=Bridge.decode I node.finish ∧
        resource e=node.count ∧ node.gain=Bridge.sign neg (weight I e)) key v v.instruction ↔
      Good I c pad neg (refPriority I) (decodedNode d cells) key v := by
    cases e : v.instruction with
    | empty => simp only [LocalSpec,Good,e]
    | edge code => simp only [LocalSpec,Good,e]
    | join l r =>
      simp only [LocalSpec,Good,e,joinFields]
      generalize decodedNode d cells l=a
      generalize decodedNode d cells r=z
      cases a <;> cases z <;> exact Iff.rfl
  exact Bool.eq_iff_iff.mpr (h.trans (same.trans (check_node_iff I c pad neg _ _ _ _).symm))

theorem local_work_cost {n : Nat} (N w d : Nat) (rs : Vector Nat n) (cells : List (Cell n))
    (leaf : Code → Node n (Ref n) → BitWork Bool) (B : Nat)
    (bound : ∀ e v,(leaf e v).bitOperations≤B) (key : Ref n) (v : Node n (Ref n)) (instruction : Instruction (Ref n)) :
    (localWork N w d rs cells leaf key v instruction).bitOperations≤B+(24*cells.length+528)*fee (parserWidth w) := by
  cases instruction with
  | empty =>
    simp only [localWork]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_left _ _)
  | edge e =>
    simp only [localWork]
    exact Nat.add_le_add (bound e v) (Nat.mul_le_mul_right _ (by omega))
  | join l r =>
    have a := lookup_work_cost w d cells l
    have b := lookup_work_cost w d cells r
    simp only [localWork,Nat.add_mul,Nat.mul_assoc] at a b ⊢
    omega


end Ohlc.NodePass
