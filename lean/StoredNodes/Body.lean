import StoredNodes.Traversal
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys NodePass
attribute [local irreducible] Bridge.vertices

def keyResult (I : Instance) (c : Component) (pad neg : Bool) (d : Nat)
    (cells : List (Cell (Bridge.vertices I).length)) (k : Ref (Bridge.vertices I).length) : Bool :=
  match decodedLookup d cells k with
  | none => false
  | some none => true
  | some (some node) => checkNode I c pad neg (refPriority I) (decodedNode d cells) k node

theorem key_refines (I : Instance) (c : Component) (pad neg : Bool) (w d : Nat)
    (cells : List (Cell (Bridge.vertices I).length))
    (lookup : Ref (Bridge.vertices I).length → BitWork (Option (Cell (Bridge.vertices I).length)))
    (rank : Ref (Bridge.vertices I).length → BitWork Nat)
    (leaf : Code → Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length) → BitWork Bool)
    (look : ∀k,(lookup k).value=decodedLookup d cells k)
    (rk : ∀k,(rank k).value=refPriority I k)
    (leg : ∀ e (v : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length)),
      (leaf e v).value=true ↔ Bridge.Legal I c pad e ∧
        source I e=Bridge.decode I v.start ∧ target I e=Bridge.decode I v.finish ∧
        resource e=v.count ∧ v.gain=Bridge.sign neg (weight I e))
    (k : Ref (Bridge.vertices I).length) :
    (checkStoredKey (fee (parserWidth w)) lookup (localStored (fee (parserWidth w)) lookup rank leaf) k).value=
      keyResult I c pad neg d cells k := by
  let rs := labels (zeroRank I)
  have exactRanks (i : Bridge.Index I) : rs[i]=zeroRank I i := by simp [rs,labels]
  have priority (k : Ref (Bridge.vertices I).length) : (rank k).value=NodePass.priority (N I) rs k := by
    rw [priority_matches I rs exactRanks,rk]
  unfold checkStoredKey keyResult
  dsimp only
  rw [look]
  cases h : decodedLookup d cells k with
  | none => rfl
  | some v =>
    cases v with
    | none => rfl
    | some v =>
      exact (local_stored_match (N I) w d rs cells lookup rank leaf look priority k v).trans
        (local_work_value I c pad neg w d rs exactRanks cells leaf leg k v)

def body {w q : Nat} (n d N p : Nat)
    (P : Heap w) (ptr : Word w) (space : 22*p+2<2^w) (large : 12<2^w)
    (H : Heap q) (labels : Word q) (dim : Dimension q n)
    (leaf : Code → Nat → Nat → Nat → Int → BitWork Bool)
    (step : Cursor w → BitWork (Option (RefPacket w × Cursor w))) : BitWork Progress :=
  let F := fee (parserWidth w)
  let lookup := poolLookup (n:=n) P ptr space large d
  let rank := storedRank (parserWidth w) N H labels dim
  let checks := checkStoredKey F lookup (localStored F lookup rank
    (fun e node => leaf e node.start.val node.finish.val node.count node.gain))
  traverse d step checks (p+1) (zeroWord (parserWidth w)) 0 0

theorem body_width_cast {w q : Nat} (count : Word w) (n d N p : Nat) (same : count.val=n)
    (P : Heap w) (ptr : Word w) (space : 22*p+2<2^w) (large : 12<2^w)
    (H : Heap q) (labs : Word q) (dim : Dimension q n)
    (leaf : Code → Nat → Nat → Nat → Int → BitWork Bool)
    (step : Cursor w → BitWork (Option (RefPacket w × Cursor w))) :
    body count.val d N p P ptr space large H labs (same.symm ▸ dim) leaf step=
      body n d N p P ptr space large H labs dim leaf step := by
  subst n
  rfl

theorem body_bound (I : Instance) (c : Component) (pad neg : Bool) {w q : Nat} (d p : Nat)
    (P : Heap w) (ptr : Word w) (space : 22*p+2<2^w) (large : 12<2^w)
    (H : Heap q) (labs : Word q) (dim : Dimension q (Bridge.vertices I).length)
    (leaf : Code → Nat → Nat → Nat → Int → BitWork Bool)
    (step : Cursor w → BitWork (Option (RefPacket w × Cursor w))) (last : Cursor w) (cost : Nat)
    (keys : List (Ref (Bridge.vertices I).length))
    (trace : Emits step d (zeroWord (parserWidth w)) keys last cost)
    (len : keys.length=p) (order : keys=decodedKeys I d)
    (cells : List (Cell (Bridge.vertices I).length))
    (look : ∀ k : Ref (Bridge.vertices I).length,
      (poolLookup P ptr space large d k).value=decodedLookup d cells k)
    (ranks : ∀ i : Bridge.Index I, (RankedStore.readRank H labs dim i).value.val=zeroRank I i)
    (leg : ∀ e (u v : Bridge.Index I) count gain,
      (leaf e u.val v.val count gain).value=true ↔ Bridge.Legal I c pad e ∧
        Bridge.decode I u=source I e ∧ Bridge.decode I v=target I e ∧
        resource e=count ∧ gain=Bridge.sign neg (weight I e))
    (scale : fee q≤fee (parserWidth w)) (edgeBound : Nat)
    (edge : ∀ e (u v : Bridge.Index I) count gain,(leaf e u.val v.val count gain).bitOperations≤edgeBound) :
    let result := body (Bridge.vertices I).length d (N I) p P ptr space large H labs dim leaf step
    result.value.accepted=checkDecodedNodes I c pad neg d cells ∧
    result.value.visited=visitedBy (keyResult I c pad neg d cells) keys ∧
    (result.value.accepted=true → result.value.visited=p) ∧
    result.bitOperations≤cost+p*((24*w+10035)*fee (parserWidth w)+edgeBound)+64*fee (parserWidth w) := by
  let n := (Bridge.vertices I).length
  let F := fee (parserWidth w)
  let lookup := poolLookup (n:=n) P ptr space large d
  let rank := storedRank (parserWidth w) (N I) H labs dim
  let l := fun e (v : Node n (Ref n)) => leaf e v.start.val v.finish.val v.count v.gain
  let checks := checkStoredKey F lookup (localStored F lookup rank l)
  have exact (k : Ref n) : (checks k).value=keyResult I c pad neg d cells k := by
    apply key_refines I c pad neg w d cells lookup rank l look
      (stored_rank_value I _ H labs dim ranks) _ k
    intro e v
    exact (leg e v.start v.finish v.count v.gain).trans
      ⟨fun ⟨a,x,y,z,t⟩ => ⟨a,x.symm,y.symm,z,t⟩,fun ⟨a,x,y,z,t⟩ => ⟨a,x.symm,y.symm,z,t⟩⟩
  let L := (8*w+3250)*F
  let B := L+(2*L+3*(15*F)+edgeBound+160*F)+16*F
  have bc : ∀ k,(checks k).bitOperations≤B := by
    intro k
    exact key_stored_cost F L _ lookup (localStored F lookup rank l)
      (pool_lookup_cost P ptr space large d)
      (local_stored_cost F L (15*F) edgeBound lookup rank l
        (pool_lookup_cost P ptr space large d) (stored_rank_cost _ _ H labs dim scale)
        (fun e v => edge e v.start v.finish v.count v.gain)) k
  have run := traverse_trace d step checks B bc _ _ keys cost trace 0 0
  dsimp only at run ⊢
  rw [len] at run
  have eq : (fun k => (checks k).value)=keyResult I c pad neg d cells := funext exact
  rw [eq] at run
  change (traverse d step checks (p+1) (zeroWord _) 0 0).value.accepted=_ ∧ _
  obtain ⟨val,visited,charge⟩ := run
  have v : keys.all (keyResult I c pad neg d cells)=checkDecodedNodes I c pad neg d cells := by
    rw [order]
    rfl
  refine ⟨val.trans v,by simpa only [Nat.zero_add] using visited,?_,?_⟩
  · intro good
    change (traverse d step checks (p+1) (zeroWord _) 0 0).value.accepted=true at good
    change (traverse d step checks (p+1) (zeroWord _) 0 0).value.visited=p
    rw [val] at good
    rw [visited,Nat.zero_add,accepted_visits_all _ _ good,len]
  · have norm : B+64*F=(24*w+10035)*F+edgeBound := by
      dsimp only [B,L]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
      omega
    change (traverse d step checks (p+1) (zeroWord _) 0 0).bitOperations≤_
    change (traverse d step checks (p+1) (zeroWord _) 0 0).bitOperations≤
      0+cost+p*(B+64*F)+64*F at charge
    rw [norm,Nat.zero_add] at charge
    exact charge

end Ohlc.StoredNodes

