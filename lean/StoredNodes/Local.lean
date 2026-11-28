import StoredNodes.Leaf
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier NodePass RankedStore

def storedRank {q n : Nat} (width N : Nat) (H : Heap q) (labels : Word q) (dim : Dimension q n)
    (r : Ref n) : BitWork Nat :=
  match r with
  | .inl k =>
    if k.isPath then
      let rank := readRank H labels dim k.finish
      ⟨rank.value.val+1,rank.bitOperations+12*fee width⟩
    else ⟨0,12*fee width⟩
  | .inr (s,_,_) => ⟨2*N+3+s,12*fee width⟩

theorem stored_rank_value (I : Instance) {q : Nat} (width : Nat) (H : Heap q)
    (labels : Word q) (dim : Dimension q (Bridge.vertices I).length)
    (rank : ∀ i : Bridge.Index I, (readRank H labels dim i).value.val=zeroRank I i)
    (r : Ref (Bridge.vertices I).length) :
    (storedRank width (N I) H labels dim r).value=refPriority I r := by
  cases r with
  | inl k => simp only [storedRank,refPriority,keyPriority]; split <;> simp [rank]
  | inr p => rcases p with ⟨s,i,j⟩; rfl

theorem stored_rank_cost {q n : Nat} (width N : Nat) (H : Heap q) (labels : Word q) (dim : Dimension q n)
    (scale : fee q≤fee width) (r : Ref n) :
    (storedRank width N H labels dim r).bitOperations≤15*fee width := by
  cases r with
  | inl k =>
    simp only [storedRank]
    split
    · simp only [read_rank_cost]
      omega
    · dsimp only; omega
  | inr p => rcases p with ⟨s,i,j⟩; simp only [storedRank]; omega

def joinStored {n : Nat} (F : Nat) (rank : Ref n → BitWork Nat) (key l r : Ref n)
    (v : Node n (Ref n)) (x y : Cell n) : BitWork Bool :=
  match x,y with
  | some a,some b =>
    let lr := rank l
    let rr := rank r
    let kr := rank key
    ⟨decide (lr.value<kr.value ∧ rr.value<kr.value ∧ a.start=v.start ∧ a.finish=b.start ∧
      b.finish=v.finish ∧ v.count=a.count+b.count ∧ v.gain=a.gain+b.gain),
      lr.bitOperations+rr.bitOperations+kr.bitOperations+128*F⟩
  | _,_ => ⟨false,32*F⟩

theorem join_stored_value {n : Nat} (F : Nat) (rank : Ref n → BitWork Nat) (key l r : Ref n)
    (v : Node n (Ref n)) (a b : Cell n) :
    (joinStored F rank key l r v a b).value=joinCheck (fun k => (rank k).value) key l r v a b := by
  cases a <;> cases b <;> rfl

theorem join_stored_cost {n : Nat} (F R : Nat) (rank : Ref n → BitWork Nat) (bound : ∀k,(rank k).bitOperations≤R)
    (key l r : Ref n) (v : Node n (Ref n)) (a b : Cell n) :
    (joinStored F rank key l r v a b).bitOperations≤3*R+128*F := by
  have h₁ := bound l
  have h₂ := bound r
  have h₃ := bound key
  cases a <;> cases b <;> simp only [joinStored] <;> omega

def localStored {n : Nat} (F : Nat) (lookup : Ref n → BitWork (Option (Cell n)))
    (rank : Ref n → BitWork Nat) (leaf : Code → Node n (Ref n) → BitWork Bool)
    (k : Ref n) (v : Node n (Ref n)) : BitWork Bool :=
  match v.instruction with
  | .empty => ⟨decide (v.start=v.finish ∧ v.count=0 ∧ v.gain=0),64*F⟩
  | .edge e => let check := leaf e v; ⟨check.value,check.bitOperations+32*F⟩
  | .join l r =>
    let x := lookup l
    let y := lookup r
    let check := joinStored F rank k l r v x.value.join y.value.join
    ⟨check.value,x.bitOperations+y.bitOperations+check.bitOperations+32*F⟩

theorem local_stored_match {n : Nat} (N w d : Nat) (rs : Vector Nat n)
    (cells : List (Cell n)) (lookup : Ref n → BitWork (Option (Cell n)))
    (rank : Ref n → BitWork Nat) (leaf : Code → Node n (Ref n) → BitWork Bool)
    (look : ∀ k,(lookup k).value=decodedLookup d cells k)
    (rv : ∀ k,(rank k).value=priority N rs k) (k : Ref n) (v : Node n (Ref n)) :
    (localStored (fee (parserWidth w)) lookup rank leaf k v).value=
      (localWork N w d rs cells leaf k v v.instruction).value := by
  unfold localStored localWork
  cases v.instruction with
  | empty => rfl
  | edge e => rfl
  | join l r =>
    simp only [join_stored_value,look,lookup_work_value]
    rw [show (fun k => (rank k).value)=priority N rs from funext rv]

theorem local_stored_cost {n : Nat} (F L R E : Nat) (lookup : Ref n → BitWork (Option (Cell n)))
    (rank : Ref n → BitWork Nat) (leaf : Code → Node n (Ref n) → BitWork Bool)
    (look : ∀ k,(lookup k).bitOperations≤L) (ranks : ∀ k,(rank k).bitOperations≤R)
    (edges : ∀ e v,(leaf e v).bitOperations≤E) (k : Ref n) (v : Node n (Ref n)) :
    (localStored F lookup rank leaf k v).bitOperations≤2*L+3*R+E+160*F := by
  unfold localStored
  cases v.instruction with
  | empty => simp only; omega
  | edge e =>
    have edge := edges e v
    simp only
    omega
  | join l r =>
    have left := look l
    have right := look r
    have j := join_stored_cost F R rank ranks k l r v (lookup l).value.join (lookup r).value.join
    simp only
    omega

end Ohlc.StoredNodes

