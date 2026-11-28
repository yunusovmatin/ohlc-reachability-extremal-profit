import TenStore.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore PowerStore

/-- Route B: ten independently bounded query arenas and a charged output arena.
 No shared-cache or single-heap capacity premise is used. -/
theorem complete_ten_query_root (I : Instance) (b : Nat) (fit : InputFits I b) :
 let out:=evaluate I b fit
 out.value=Preparation.evaluate I ∧
 ResultsRep out.output (global_large I b) out.result (Preparation.evaluate I) ∧
 DirectoryRep out.output (directorySpace I b) out.directory out.queries.refs ∧
 (∀i : Fin 10,ScalarRep (get out.queries.heaps i) (global_large I b) (get out.queries.refs i)
   (componentValue I (componentAt i) (signAt i))) ∧
 (∀id : Fin 11,(arenaAt out id).next<2^(globalWidth I b) ∧
   (arenaAt out id).allocatedWords<2^(globalWidth I b)) ∧
 out.output.next=3 ∧ out.output.allocatedWords=33 ∧
 totalWords out*globalWidth I b≤480000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1)*combinedWidth I b ∧
 wordWidth out.value.markedLo≤globalWidth I b+3 ∧ wordWidth out.value.markedHi≤globalWidth I b+3 ∧
 wordWidth out.value.quotaLo≤globalWidth I b+3 ∧ wordWidth out.value.quotaHi≤globalWidth I b+3 ∧
 out.bitOperations≤2000000000000000000*(N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2 ∧
 (∀a : ArenaAddress (globalWidth I b),
  decodeArenaAddress (globalWidth I b) (encodeArenaAddress a).1 (encodeArenaAddress a).2.1 (encodeArenaAddress a).2.2=some a ∧
  natWidth (encodeArenaAddress a).1+natWidth (encodeArenaAddress a).2.1+natWidth (encodeArenaAddress a).2.2≤164*combinedWidth I b) := by
 have widths:=output_scalar_widths I b fit
 refine ⟨evaluate_value I b fit,evaluate_rep I b fit,final_directory_rep I b fit,?_,
  all_arenas_finite I b fit,output_next I b fit,output_words I b fit,total_storage_bits I b fit,
  widths.1,widths.2.1,widths.2.2.1,widths.2.2.2,evaluate_bit_cost I b fit,
  fun a=>⟨arena_address_roundtrip a,arena_address_width I b a⟩⟩
 intro i
 rw [evaluate_query_heaps]
 have rep:=run_ten_rep I b fit i
 rw [expected_get] at rep
 exact rep

/-- Physical correctness is a separate composition, with the unchanged gap condition. -/
theorem controller_output_correct (I : Instance) (b : Nat) (fit : InputFits I b)
 (gap : GaplessFrom I.first.O I.bars) :
 Represents (evaluate I b fit).value.markedLo (ControllerMarked I) ∧
 RepresentsMaximum (evaluate I b fit).value.markedHi (ControllerMarked I) ∧
 Represents (evaluate I b fit).value.quotaLo (ControllerQuota I) ∧
 RepresentsMaximum (evaluate I b fit).value.quotaHi (ControllerQuota I) ∧
 ((evaluate I b fit).value.quotaEmpty=true ↔ ¬∃w,ControllerQuota I w) := by
 rw [evaluate_value]
 exact Preparation.evaluate_correct I gap
end Ohlc.TenStore
