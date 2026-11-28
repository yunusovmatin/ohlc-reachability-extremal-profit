import Gate5.Store
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace Ohlc.Gate5
open Storage Bit Arena Tropical RecordStore PostShape

structure Dispatch (q : Nat) where
  scores : Scores q
  accepted : Bool
  written : Nat
  visits : Nat
  bitOperations : Nat

/-- Fuel counts remaining protocol records. Only the success branch recurs.
    The owned bank remains represented even when a later record rejects. -/
def dispatch {q : Nat} (call : Fin 10 → BitWork (Option (Wire q))) :
    (start fuel : Nat) → start+fuel≤10 → Scores q → Dispatch q
  | _,0,_,dst => ⟨dst,true,0,0,8*fee q⟩
  | start,k+1,room,dst =>
    let i : Fin 10 := ⟨start,by omega⟩
    let slot := call i
    match slot.value with
    | none => ⟨dst,false,0,1,slot.bitOperations+32*fee q⟩
    | some score =>
      let next := putScore dst i score
      let tail := dispatch call (start+1) k (by omega) next.value
      ⟨tail.scores,tail.accepted,tail.written+1,tail.visits+1,
        slot.bitOperations+next.bitOperations+tail.bitOperations+32*fee q⟩

def SlotResult {q : Nat} (call : Fin 10 → BitWork (Option (Wire q))) (i : Fin 10) :
    Option Weight := (call i).value.map decodeWire

theorem dispatch_contract {q : Nat} (call : Fin 10 → BitWork (Option (Wire q)))
    (start k : Nat) (room : start+k≤10) (dst : Scores q) :
    let r := dispatch call start k room dst
    r.written≤k ∧ r.visits≤k ∧
    (r.accepted=true → r.written=k ∧ r.visits=k) ∧
    (r.accepted=false → r.written<k ∧ r.visits=r.written+1 ∧
      ∀ i : Fin 10, i.val=start+r.written → SlotResult call i=none) ∧
    (∀ i : Fin 10, start≤i.val → i.val<start+r.written →
      SlotResult call i=some (loadScore r.scores i).value) ∧
    (∀ i : Fin 10, (i.val<start ∨ start+r.written≤i.val) →
      (loadScore r.scores i).value=(loadScore dst i).value) ∧
    r.scores.ptr=dst.ptr ∧ r.scores.heap.next=dst.heap.next ∧
    r.scores.heap.allocatedWords=dst.heap.allocatedWords := by
  induction k generalizing start dst with
  | zero =>
    simp only [dispatch, Nat.add_zero]
    refine ⟨by decide,by decide,fun _=>⟨trivial,trivial⟩,by simp,?_,fun _ _=>trivial,trivial,trivial,trivial⟩
    intro i a b
    omega
  | succ k ih =>
    let id : Fin 10 := ⟨start,by omega⟩
    cases v : (call id).value with
    | none =>
      simp only [dispatch]
      change (call ⟨start,by omega⟩).value=none at v
      simp only [v,Nat.add_zero]
      refine ⟨by omega,by omega,by simp,?_,?_,fun _ _=>trivial,trivial,trivial,trivial⟩
      · intro _
        refine ⟨by omega,trivial,?_⟩
        intro i h
        have eq : i=id := Fin.ext h
        rw [eq]
        unfold SlotResult
        change (call id).value=none at v
        rw [v]
        rfl
      · intro i a b
        omega
    | some p =>
      let next := putScore dst id p
      let t := dispatch call (start+1) k (by omega) next.value
      have contract := ih (start+1) (by omega) next.value
      change _ at contract
      obtain ⟨written,visits,yes,no,stored,frame,ptr,num,words⟩ := contract
      change (∀ i : Fin 10, start+1≤i.val → i.val<start+1+t.written →
        SlotResult call i=some (loadScore t.scores i).value) at stored
      change (∀ i : Fin 10, (i.val<start+1 ∨ start+1+t.written≤i.val) →
        (loadScore t.scores i).value=(loadScore next.value i).value) at frame
      change t.written≤k at written
      change t.visits≤k at visits
      change (t.accepted=true → t.written=k ∧ t.visits=k) at yes
      change (t.accepted=false → t.written<k ∧ t.visits=t.written+1 ∧
        ∀ i : Fin 10, i.val=start+1+t.written → SlotResult call i=none) at no
      obtain ⟨ptr',num',words',_⟩ := put_score_contract dst id p
      change (call ⟨start,by omega⟩).value=some p at v
      simp only [dispatch,v]
      change t.written+1≤k+1 ∧ t.visits+1≤k+1 ∧
        (t.accepted=true → t.written+1=k+1 ∧ t.visits+1=k+1) ∧
        (t.accepted=false → t.written+1<k+1 ∧ t.visits+1=t.written+1+1 ∧
          ∀ i : Fin 10, i.val=start+(t.written+1) → SlotResult call i=none) ∧
        (∀ i : Fin 10, start≤i.val → i.val<start+(t.written+1) →
          SlotResult call i=some (loadScore t.scores i).value) ∧
        (∀ i : Fin 10, (i.val<start ∨ start+(t.written+1)≤i.val) →
          (loadScore t.scores i).value=(loadScore dst i).value) ∧
        t.scores.ptr=dst.ptr ∧ t.scores.heap.next=dst.heap.next ∧
        t.scores.heap.allocatedWords=dst.heap.allocatedWords
      refine ⟨by omega,by omega,?_,?_,?_,?_,ptr.trans ptr',num.trans num',words.trans words'⟩
      · intro h
        obtain ⟨wa,vi⟩ := yes h
        exact ⟨by omega,by omega⟩
      · intro h
        obtain ⟨wa,vi,first⟩ := no h
        exact ⟨by omega,by omega,fun i eq=>first i (by omega)⟩
      · intro i lower upper
        by_cases atHead : i.val=start
        · have eq : i=id := Fin.ext atHead
          have get : (loadScore t.scores i).value=(loadScore next.value i).value :=
            frame i (Or.inl (by omega))
          rw [get]
          change SlotResult call i=some (loadScore (putScore dst id p).value i).value
          rw [put_score_value,if_pos eq,eq]
          change (call id).value=some p at v
          simp only [SlotResult,v,Option.map_some]
        · exact stored i (by omega) (by omega)
      · intro i outside
        have noid : i≠id := by
          intro eq
          have e : i.val=start := congrArg Fin.val eq
          rcases outside with h|h <;> omega
        rw [frame i (by rcases outside with h|h
                        · exact Or.inl (by omega)
                        · exact Or.inr (by omega))]
        exact (put_score_value dst id i p).trans (if_neg noid)

theorem dispatch_cost {q : Nat} (call : Fin 10 → BitWork (Option (Wire q))) (B : Nat)
    (bounded : ∀ i,(call i).bitOperations≤B)
    (start k : Nat) (room : start+k≤10) (dst : Scores q) :
    let r := dispatch call start k room dst
    r.bitOperations≤r.visits*(B+58*fee q)+8*fee q := by
  induction k generalizing start dst with
  | zero =>
    simp only [dispatch,Nat.zero_mul,Nat.zero_add,Nat.le_refl]
  | succ k ih =>
    let i : Fin 10 := ⟨start,by omega⟩
    have here := bounded i
    cases h : (call i).value with
    | none =>
      change (call ⟨start,by omega⟩).value=none at h
      simp only [dispatch,h,Nat.one_mul]
      change (call i).bitOperations+32*fee q≤B+58*fee q+8*fee q
      omega
    | some p =>
      let entry := putScore dst i p
      have c := (put_score_contract dst i p).2.2.2
      have tail := ih (start+1) (by omega) entry.value
      change (call ⟨start,by omega⟩).value=some p at h
      simp only [dispatch,h]
      let t := dispatch call (start+1) k (by omega) entry.value
      change t.bitOperations≤t.visits*(B+58*fee q)+8*fee q at tail
      change (call i).bitOperations+entry.bitOperations+t.bitOperations+32*fee q≤
        (t.visits+1)*(B+58*fee q)+8*fee q
      change entry.bitOperations=26*fee q at c
      simp only [Nat.add_mul,Nat.one_mul]
      omega

end Ohlc.Gate5
