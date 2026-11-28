import Ohlc.CacheTheorem

set_option autoImplicit false
namespace Ohlc
namespace CacheArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend

def QuadWell (v : Int × Int × Int × Int) : Prop :=
  (v.2.2.1≤v.1 ∧ v.1≤v.2.1) ∧ (v.2.2.1≤v.2.2.2 ∧ v.2.2.2≤v.2.1)

def restoreCandle (v : Int × Int × Int × Int) (well : QuadWell v) : Candle :=
  ⟨v.1,v.2.1,v.2.2.1,v.2.2.2,well.1,well.2⟩

def restoreBars (vs : List (Int × Int × Int × Int)) (well : ∀v∈vs,QuadWell v) : List Candle :=
  match vs with
  | [] => []
  | v::vs => restoreCandle v (well v List.mem_cons_self)::restoreBars vs (fun x hx=>well x (List.mem_cons_of_mem v hx))

theorem candle_fields_well (b : Candle) : QuadWell (candleFields b) := ⟨b.open_bounds,b.close_bounds⟩

theorem restore_bars_exact (bs : List Candle) (well : ∀v∈bs.map candleFields,QuadWell v) :
    restoreBars (bs.map candleFields) well=bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,restoreBars,ih]
    cases b; rfl

theorem restore_bars_of_eq (vs : List (Int × Int × Int × Int)) (bs : List Candle)
    (eq : vs=bs.map candleFields) (well : ∀v∈vs,QuadWell v) : restoreBars vs well=bs := by
  subst vs
  exact restore_bars_exact bs well

/-- Full typed decoder for theorem/inspection use. All computational fields
    come from decoded stored objects, while validity/equality proofs erase.
    The production constructor never invokes this decoder. -/
def reifyCache {q : Nat} (I : Instance) (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (C : Cache I) (rep : CacheRep I H large ptr C) : Cache I :=
  let decoded:=decodedCache H large ptr
  have exact:=decoded_cache_exact I H large ptr C rep
  have bars : decoded.bars=C.bars.map candleFields := congrArg CacheFields.bars exact
  have good : ∀v∈decoded.bars,QuadWell v := by
    rw [bars]
    intro v hv
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hv
    exact candle_fields_well c
  ⟨restoreBars decoded.bars good,decoded.parameters.count,decoded.critical,
    by exact (restore_bars_of_eq decoded.bars C.bars bars good).trans C.bars_eq,
    by have eq:=congrArg (fun x:CacheFields=>x.parameters.count) exact; exact eq.trans C.size_eq,
    by have eq:=congrArg CacheFields.critical exact; exact eq.trans C.critical_eq⟩

theorem cache_value_unique (I : Instance) (C D : Cache I) : C=D := by
  cases C with
  | mk bars size critical be se ce =>
    cases D with
    | mk bars2 size2 critical2 be2 se2 ce2 =>
      have a : bars=bars2:=be.trans be2.symm
      have b : size=size2:=se.trans se2.symm
      have c : critical=critical2:=ce.trans ce2.symm
      cases a; cases b; cases c; rfl

theorem reified_cache_exact (I : Instance) (b : Nat) (fit : InputFits I b) :
    reifyCache I (constructCache I b fit).heap (global_large I b) (constructCache I b fit).value
      (buildCache I).value (cache_rep_exact I b fit)=(buildCache I).value :=
  cache_value_unique I _ _

/-- Exact typed Cache reification together with the complete representation,
    capacity, allocation, operand and bit-cost root. -/
theorem stored_cache_root (I : Instance) (b : Nat) (fit : InputFits I b) :
    reifyCache I (constructCache I b fit).heap (global_large I b) (constructCache I b fit).value
      (buildCache I).value (cache_rep_exact I b fit)=(buildCache I).value ∧
    CacheRep I (constructCache I b fit).heap (global_large I b) (constructCache I b fit).value (buildCache I).value ∧
    Extension (observeInput I b fit).heap (constructCache I b fit).heap ∧
    (constructCache I b fit).heap.next<2^(globalWidth I b) ∧
    (constructCache I b fit).heap.next≤52*N I+9 ∧
    (constructCache I b fit).heap.allocatedWords≤260*N I+46 ∧
    (constructCache I b fit).bitOperations≤60000000000*(N I+1)*(combinedWidth I b)^2 ∧
    ScanSafe (observeInput I b fit).heap (global_large I b) I.first.H (4*N I)
      (observeInput I b fit).value.1 :=
  ⟨reified_cache_exact I b fit,cache_rep_exact I b fit,cache_extends_input I b fit,
    cache_capacity I b fit,cache_next_bound I b fit,cache_word_bound I b fit,cache_bit_bound I b fit,
    (audited_input_root I b fit).2.2.2.2.2.2.1⟩

end CacheArena
end Ohlc
