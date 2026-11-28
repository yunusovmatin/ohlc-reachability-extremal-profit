import Continuation
set_option autoImplicit false
namespace Ohlc.SingleQuery
open Storage Bit Arena Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier Continuation

def finish (F : Nat) (metaCharge : Nat) (nodes : BitWork Progress)
    (score : Unit → BitWork Weight) (check : Weight → BitWork Bool) : BitWork (Option Weight) :=
  if nodes.value.accepted then
    let s := score ()
    let r := check s.value
    ⟨if r.value then some s.value else none,
      metaCharge+nodes.bitOperations+s.bitOperations+r.bitOperations+128*F⟩
  else ⟨none,metaCharge+nodes.bitOperations+128*F⟩

theorem original_shape_reject (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trust : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1))
    (here : ParsedHere (widened_large (global_large I b)) id x base a)
    (fail : shapeGate a.hdr (metadata I b fit id).value ≠ true) :
    queryOne I b fit id x trust base a here =
      ⟨none,(metadata I b fit id).bitOperations+128*fee (parserWidth (globalWidth I b+1))⟩ := by
  unfold queryOne
  exact dif_neg fail

theorem header_shape_reject (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat) (hdr : QueryHeader (globalWidth I b+1))
    (backed : advance base hdr≤x.words.size) (space : 22*headerCount hdr+2<2^(globalWidth I b+1))
    (fail : shapeGate hdr (metadata I b fit id).value ≠ true) :
    queryAtHeader I b fit id x base hdr backed space =
      ⟨none,(metadata I b fit id).bitOperations+128*fee (parserWidth (globalWidth I b+1))⟩ := by
  unfold queryAtHeader
  exact dif_neg fail

end Ohlc.SingleQuery
