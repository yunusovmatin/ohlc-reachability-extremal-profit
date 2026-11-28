import StoredNodes.QueryPool
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier Loop

/-- Search the allocated candidate chain. The external code is only compared;
    its numeric fields never become loop bounds or heap addresses. -/
def seekCode {q : Nat} (H : Heap q) (large : 12<2^q) (width : Nat) (needle : Code) :
    Nat → Word q → Nat → BitWork (Option (Word q))
  | 0,_,cost => ⟨none,cost+8*fee width⟩
  | m+1,ptr,cost =>
    let head := readCodeNode H large ptr
    let spent := cost+head.bitOperations+64*fee width
    if head.value.1=needle then ⟨some ptr,spent⟩
    else seekCode H large width needle m head.value.2 spent

theorem seek_code_value {q : Nat} (H : Heap q) (large : 12<2^q) (width : Nat) (e : Code)
    (xs : List Code) (ptr : Word q) (repr : CodesRep H large ptr xs) (spent : Nat) :
    let r := seekCode H large width e xs.length ptr spent
    (r.value=none ↔ e∉xs) ∧
      ∀ hit, r.value=some hit → e∈xs ∧ ∃ tail, CodesRep H large hit (e::tail) := by
  dsimp only
  induction xs generalizing ptr spent with
  | nil => simp [seekCode]
  | cons x xs ih =>
    have head := codes_head H large ptr x xs repr
    simp only [List.length_cons,seekCode,head.1]
    by_cases yes : x=e
    · subst x
      simp only [if_true,Option.some_ne_none,List.mem_cons, true_or,not_true_eq_false,
        iff_self,Option.some.injEq,true_and]
      intro hit eq
      subst hit
      exact ⟨xs,repr⟩
    · simp only [if_neg yes]
      obtain ⟨none,hit⟩ := ih _ head.2 (spent+(readCodeNode H large ptr).bitOperations+64*fee width)
      refine ⟨?_,?_⟩
      · rw [none]
        simp [Ne.symm yes]
      · intro out eq
        obtain ⟨mem,tail,rep⟩ := hit out eq
        exact ⟨List.mem_cons_of_mem x mem,tail,rep⟩

theorem seek_code_charge {q : Nat} (H : Heap q) (large : 12<2^q) (width : Nat)
    (scale : fee q≤fee width) (e : Code) (m : Nat) (ptr : Word q) (spent : Nat) :
    (seekCode H large width e m ptr spent).bitOperations≤spent+(89*m+8)*fee width := by
  induction m generalizing ptr spent with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    simp only [seekCode,read_node_cost]
    have child := ih (readCodeNode H large ptr).value.2 (spent+25*fee q+64*fee width)
    have f := Nat.mul_le_mul_left 25 scale
    split <;> try dsimp only
    all_goals
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at child ⊢ <;> omega

end Ohlc.StoredNodes

