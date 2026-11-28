import CanonicalProducer
set_option autoImplicit false
namespace Ohlc.PostShape
open Storage Bit Arena Weighted Tropical WitnessCertificate GuardedVerifier StoredNodes CompleteVerifier Continuation

/-- Run the existing root checker at the already computed wire width. The
    transport acts on the whole function, with no change to the buffer. -/
def rootAtWidth {w q : Nat} (wire : Nat) (same : wire=w) :
    (x : External w) → (base : Nat) → (h : QueryHeader w) →
    base+15+22*headerCount h≤x.words.size →
    22*headerCount h+2<2^w → 12<2^w → Meta q → Weight → BitWork Bool :=
  RawFilter.atWidth wire same (fun k => @rootAt k q)

theorem root_at_width_exact {w q : Nat} (wire : Nat) (same : wire=w) :
    rootAtWidth (q:=q) wire same=@rootAt w q := by
  subst wire
  rfl

theorem root_at_width_bound (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (here : ParsedHere (widened_large (global_large I b)) id x base a)
    (shape : QueryShape I (widened_large (global_large I b)) id a) (raw : Weight)
    (q : Nat) (width : q=globalWidth I b) :
    let backed := physically_backed here
    let space := pool_space x trusted base _ backed
    (rootAtWidth (q+1) (congrArg (·+1) width) x base a.hdr backed space
      (widened_large (global_large I b)) (metadata I b fit id).value raw).bitOperations≤
        3000000000*(scale I b x)^9 := by
  dsimp only
  rw [root_at_width_exact]
  exact root_at_bound I b fit id x trusted base a here shape raw

end Ohlc.PostShape
