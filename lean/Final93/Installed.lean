import Final93.Wire
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.Final93
open Storage Bit Arena Tropical Weighted Total WitnessCertificate WitnessFinish Witness GuardedVerifier StoredNodes CompleteVerifier

structure Replay (w : Nat) where
  report : Scatter.Results
  certificate : External w
  accepted : Bool

/-- Retain the ordinary executable producer and verifier. The returned
    charge includes their existing counters. This declaration does not
    assert that the inherited producer's counter covers its native width
    traversals. -/
def replay (I : Instance) (b : Nat) (fit : InputFits I b) : BitWork (Replay (globalWidth I b+1)) :=
  let e := emit I b fit
  let tx := emittedHandoff I b fit e
  let check := Gate5.run I b fit tx.value
  let cfg := configuration I b
  ⟨⟨e.witness.value,tx.value,check.value⟩,e.bitOperations+tx.bitOperations+check.bitOperations+
    cfg.bitOperations+32*fee (cfg.value+1)⟩

def ReplayFacts (I : Instance) (b : Nat) (fit : InputFits I b) : Prop :=
  let w := globalWidth I b+1
  let r := replay I b fit
  r.value.certificate=emittedInput I b fit ∧ r.value.accepted=true ∧
  r.value.report=(TenStore.evaluate I b fit).value ∧
  (GaplessFrom I.first.O I.bars → ResultsCorrect I r.value.report) ∧
  r.bitOperations≤2100000000000000000*budgetFactor I b+
    (2*(configuration I b).bitOperations+(30*(1500*volume I)+82)*fee w)+
    22000000000000000000*(N I+w+1500*volume I+2)^9

attribute [local irreducible] emit construct actualImage Gate5.run replay

theorem replay_facts (I : Instance) (b : Nat) (fit : InputFits I b) : ReplayFacts I b fit := by
  let e := emit I b fit
  let t := emittedHandoff I b fit e
  let w := globalWidth I b+1
  obtain ⟨hw,cost,_,_,_,certificate,_,_,_,_,_,_,_,_,_,_,m,_,_,tx,pass,checked⟩ := wire_facts I b fit
  have ms : t.value.words.size≤1500*volume I := by
    simpa only [volume,Nat.mul_assoc] using m
  have cp := Nat.mul_le_mul_right (fee w)
    (show 30*t.value.words.size+50≤30*(1500*volume I)+50 by omega)
  have tc := Nat.le_trans tx (Nat.add_le_add_left cp (configuration I b).bitOperations)
  have fe : fee ((configuration I b).value+1)=fee w := by rw [configuration_value]
  have source : e.witness.value=(TenStore.evaluate I b fit).value :=
    (congrArg World.value hw).trans (construct_value I b fit)
  unfold ReplayFacts replay
  dsimp only
  refine ⟨certificate,pass,source,?_,?_⟩
  · intro gap
    rw [source]
    exact results_from_core I _ gap (TenStore.controller_output_correct I b fit gap)
  · rw [fe]
    change e.bitOperations+t.bitOperations+(Gate5.run I b fit t.value).bitOperations+
      (configuration I b).bitOperations+32*fee w≤2100000000000000000*budgetFactor I b+
        (2*(configuration I b).bitOperations+(30*(1500*volume I)+82)*fee w)+
        22000000000000000000*(N I+w+1500*volume I+2)^9
    change e.bitOperations≤2100000000000000000*budgetFactor I b at cost
    change t.bitOperations≤(configuration I b).bitOperations+(30*(1500*volume I)+50)*fee w at tc
    change (Gate5.run I b fit t.value).bitOperations≤22000000000000000000*(N I+w+1500*volume I+2)^9 at checked
    simp only [Nat.add_mul] at tc ⊢
    omega

end Ohlc.Final93
