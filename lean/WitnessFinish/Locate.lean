import WitnessSchedule
set_option autoImplicit false
namespace Ohlc.WitnessFinish
open Storage Bit Witness WitnessSchedule MatrixStore

/-- The stored directory is searched from the newest descriptor backwards. -/
def locate {q : Nat} (H : Heap q) (space : 14<2^q) (key : Word q) :
    Nat → Word q → BitWork (Option (Word q))
  | 0, _ => ⟨none,4*fee q⟩
  | fuel+1, ptr =>
    let f := loadPrepared H ptr space
    if f.value.labels=key then
      ⟨some ptr,f.bitOperations+12*fee q⟩
    else
      let rest := locate H space key fuel f.value.vertices
      ⟨rest.value,f.bitOperations+rest.bitOperations+12*fee q⟩

theorem locate_cost {q : Nat} (H : Heap q) (space : 14<2^q) (key : Word q) (fuel : Nat) (ptr : Word q) :
    (locate H space key fuel ptr).bitOperations≤(56*fuel+4)*fee q := by
  induction fuel generalizing ptr with
  | zero => simp [locate]
  | succ fuel ih =>
    dsimp only [locate]
    rw [load_prepared_cost]
    split
    · dsimp only
      rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul]
      omega
    · have h := ih (loadPrepared H ptr space).value.vertices
      dsimp only
      rw [Nat.add_mul] at h
      rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul]
      omega

theorem locate_exact {q n : Nat} {H : Heap q} {large : 12<2^q} {space : 14<2^q}
    {dim : Dimension q n} {ptr : Word q} {ls : List (Layer n)}
    (chain : Chain H large space dim ptr ls) (key : Word q) (L : Layer n)
    (atStage : ls[key.val]?=some L) :
    ∃p f,(locate H space key ls.length ptr).value=some p ∧
      StoredPreparation.Node H p space f ∧ f.labels=key ∧ LayerRep H large space p dim L := by
  induction chain with
  | empty => simp at atStage
  | @push p prev ls layer f node back label cells old ih =>
    rw [List.getElem?_append] at atStage
    have load := load_prepared_exact H p space f node
    rw [List.length_append,List.length_singleton]
    dsimp only [locate]
    rw [load]
    split at atStage
    · rename_i lt
      have ne : f.labels≠key := fun e => by
        have same := congrArg Fin.val e
        omega
      rw [if_neg ne,back]
      exact ih atStage
    · rename_i ge
      have hit : key.val-ls.length=0 := by
        by_cases h : key.val-ls.length=0
        · exact h
        · have miss : ([layer] : List (Layer n))[key.val-ls.length]?=none :=
            List.getElem?_eq_none (by simp; omega)
          rw [miss] at atStage
          cases atStage
      have eq : f.labels=key := Fin.ext (by omega)
      rw [if_pos eq]
      rw [hit] at atStage
      cases atStage
      exact ⟨p,f,rfl,node,eq,cells⟩

end Ohlc.WitnessFinish
