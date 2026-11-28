import StoredNodes.Local
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys NodePass

def checkStoredKey {n : Nat} (F : Nat) (get : Ref n → BitWork (Option (Cell n)))
    (verify : Ref n → Node n (Ref n) → BitWork Bool) (k : Ref n) : BitWork Bool :=
  let r := get k
  match r.value with
  | none => ⟨false,r.bitOperations+16*F⟩
  | some none => ⟨true,r.bitOperations+16*F⟩
  | some (some node) =>
    let answer := verify k node
    ⟨answer.value,r.bitOperations+answer.bitOperations+16*F⟩

theorem key_stored_cost {n : Nat} (F L C : Nat) (get : Ref n → BitWork (Option (Cell n)))
    (verify : Ref n → Node n (Ref n) → BitWork Bool)
    (a : ∀k,(get k).bitOperations≤L) (b : ∀k v,(verify k v).bitOperations≤C) (k : Ref n) :
    (checkStoredKey F get verify k).bitOperations≤L+C+16*F := by
  have p := a k
  unfold checkStoredKey
  dsimp only
  cases h : (get k).value with
  | none => simp only; omega
  | some v =>
    cases v with
    | none => simp only; omega
    | some v => have q := b k v; simp only; omega

structure Progress where
  accepted : Bool
  visited : Nat

/-- The stream cursor and budget are the only changing operational state.
    The two immutable stores are accessed through the selected callbacks. -/
def traverse {w n : Nat} (d : Nat) (step : Cursor w → BitWork (Option (RefPacket w × Cursor w)))
    (check : Ref n → BitWork Bool) : Nat → Cursor w → Nat → Nat → BitWork Progress
  | 0,_,visited,charge => ⟨⟨false,visited⟩,charge+16*fee (parserWidth w)⟩
  | fuel+1,k,visited,charge =>
    let r := step k
    let spent := charge+r.bitOperations+64*fee (parserWidth w)
    match r.value with
    | none => ⟨⟨true,visited⟩,spent⟩
    | some (packet,next) =>
      match decodeRef n d packet with
      | none => ⟨⟨false,visited⟩,spent⟩
      | some ref =>
        let ans := check ref
        if ans.value then traverse d step check fuel next (visited+1) (spent+ans.bitOperations)
        else ⟨⟨false,visited+1⟩,spent+ans.bitOperations⟩

def visitedBy {n : Nat} (check : Ref n → Bool) : List (Ref n) → Nat
  | [] => 0
  | k::ks => if check k then 1+visitedBy check ks else 1

theorem traverse_trace {w n : Nat} (d : Nat) (step : Cursor w → BitWork (Option (RefPacket w × Cursor w)))
    (check : Ref n → BitWork Bool) (B : Nat) (bound : ∀k,(check k).bitOperations≤B)
    (start last : Cursor w) (keys : List (Ref n)) (streamCost : Nat)
    (trace : Emits step d start keys last streamCost) (visited charge : Nat) :
    let r := traverse d step check (keys.length+1) start visited charge
    r.value.accepted=keys.all (fun k => (check k).value) ∧
    r.value.visited=visited+visitedBy (fun k => (check k).value) keys ∧
    r.bitOperations≤charge+streamCost+keys.length*(B+64*fee (parserWidth w))+64*fee (parserWidth w) := by
  induction trace generalizing visited charge with
  | stop k h => simp [traverse,h,visitedBy]
  | push k k' last p r rs cost h decoded tail ih =>
    have b := bound r
    let F := fee (parserWidth w)
    rw [List.length_cons,traverse]
    dsimp only
    rw [h]
    dsimp only
    rw [decoded]
    dsimp only
    by_cases yes : (check r).value=true
    · have later := ih (visited+1) (charge+(step k).bitOperations+64*F+(check r).bitOperations)
      simp only [List.all_cons,visitedBy,if_pos yes,yes,if_true,Bool.true_and]
      change (traverse d step check (rs.length+1) k' (visited+1)
        (charge+(step k).bitOperations+64*F+(check r).bitOperations)).value.accepted=_ ∧ _
      refine ⟨later.1,?_,?_⟩
      · rw [later.2.1]
        omega
      · have run := later.2.2
        simp only [F,Nat.add_mul,Nat.mul_one] at run ⊢
        omega
    · have no : (check r).value=false := by cases e : (check r).value <;> simp_all
      simp only [List.all_cons,visitedBy,no,Bool.false_eq_true,Bool.false_and,if_false]
      constructor
      · trivial
      · constructor
        · trivial
        · simp only [Nat.add_mul,Nat.mul_one]
          omega

theorem accepted_visits_all {n : Nat} (f : Ref n → Bool) (ks : List (Ref n))
    (ok : ks.all f=true) : visitedBy f ks=ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    simp only [visitedBy,if_pos a,ih b,List.length_cons,Nat.add_comm]

end Ohlc.StoredNodes

