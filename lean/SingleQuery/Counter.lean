import SingleQuery.AcceptedBranch
import SingleQuery.Width
set_option autoImplicit false
namespace Ohlc.SingleQuery
open Storage Bit Arena Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier Continuation

/-- This is a bound on the preserved counter. Inherited executable
    recomputation of width is a separate operational obligation. -/
theorem header_counter_bound (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trust : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1))
    (here : ParsedHere (widened_large (global_large I b)) id x base a)
    (backed : advance base a.hdr≤x.words.size) (space : 22*headerCount a.hdr+2<2^(globalWidth I b+1)) :
    (evaluateHeader I b fit id x base a.hdr backed space).bitOperations≤
      10^18*(scale I b x)^9 := by
  rw [header_query_exact I b fit id x trust base a here backed space]
  exact query_one_cost I b fit id x trust base a here

theorem finish_rejects_node (F charge : Nat) (nodes : BitWork Progress)
    (score : Unit → BitWork Weight) (check : Weight → BitWork Bool)
    (reject : nodes.value.accepted=false) :
    finish F charge nodes score check=⟨none,charge+nodes.bitOperations+128*F⟩ := by
  simp only [finish,reject,Bool.false_eq_true,if_false]

theorem finish_checks_root (F charge : Nat) (nodes : BitWork Progress)
    (score : Unit → BitWork Weight) (check : Weight → BitWork Bool)
    (accept : nodes.value.accepted=true) :
    (finish F charge nodes score check).value =
      if (check (score ()).value).value then some (score ()).value else none := by
  simp only [finish,accept,if_true]

end Ohlc.SingleQuery

