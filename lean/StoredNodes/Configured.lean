import StoredNodes.Configuration
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys NodePass
open CandidateArena StoredPreparation RankedStore MatrixStore
attribute [local irreducible] Bridge.vertices graphInput

theorem at_configuration_exact (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (shape : QueryShape I (widened_large (global_large I b)) id a)
    (backed : base+15+22*headerCount a.hdr≤x.words.size)
    (space : 22*headerCount a.hdr+2<2^(globalWidth I b+1)) (q : Nat) (width : q=globalWidth I b) :
    atConfiguration I b fit id x base a shape backed space q width=
      fromPhysical I b fit id x base a shape backed space := by
  subst q
  rfl

def storedNodeCheck (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (shape : QueryShape I (widened_large (global_large I b)) id a)
    (backed : base+15+22*headerCount a.hdr≤x.words.size)
    (space : 22*headerCount a.hdr+2<2^(globalWidth I b+1)) : BitWork Progress :=
  let config := configuration I b
  let answer := atConfiguration I b fit id x base a shape backed space config.value (configuration_value I b)
  ⟨answer.value,answer.bitOperations+config.bitOperations⟩

theorem stored_node_check_value (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (shape : QueryShape I (widened_large (global_large I b)) id a)
    (backed : base+15+22*headerCount a.hdr≤x.words.size)
    (space : 22*headerCount a.hdr+2<2^(globalWidth I b+1)) :
    (storedNodeCheck I b fit id x base a shape backed space).value=
      (fromPhysical I b fit id x base a shape backed space).value := by
  simp only [storedNodeCheck,at_configuration_exact]

theorem stored_node_check_cost (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (shape : QueryShape I (widened_large (global_large I b)) id a)
    (backed : base+15+22*headerCount a.hdr≤x.words.size)
    (space : 22*headerCount a.hdr+2<2^(globalWidth I b+1)) :
    (storedNodeCheck I b fit id x base a shape backed space).bitOperations=
      (fromPhysical I b fit id x base a shape backed space).bitOperations+
        (configuration I b).bitOperations := by
  simp only [storedNodeCheck,at_configuration_exact]

end Ohlc.StoredNodes

