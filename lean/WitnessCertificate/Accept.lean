import WitnessCertificate.QueryAccept
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.WitnessCertificate
open Storage Arena Bit Witness Weighted Tropical WitnessFinish
attribute [local irreducible] construct readOutput ProvenancePass.complete

theorem parse_weight_value {w : Nat} (large : 12<2^w) (p : Wire w) (z : Weight)
    (ok : parseWeight large p=some z) : decodeWire p=z := by
  unfold parseWeight at ok
  split at ok
  · rename_i e
    cases ok
    rw [e,decode_infinity]
  · cases g : parseGain large p with
    | none => simp [g] at ok
    | some x =>
      have h : .finite x=z := by simpa only [g,Option.map_some,Option.some.injEq] using ok
      obtain ⟨fit,enc⟩ := parse_gain_canonical large p x g
      rw [enc,decode_encode_weight,h]

theorem packet_value_parse {w : Nat} (large : 12<2^w) (p : Wire w)
    (valid : (parseWeight large p).isSome=true) :
    parseWeight large p=some (decodeWire p) := by
  cases e : parseWeight large p with
  | none => simp [e] at valid
  | some z => rw [parse_weight_value large p z e]

def resultId {w : Nat} (g : Goal) (p : OutputPacket w) : Word w :=
  match g with
  | .markedLo => p.markedLoId
  | .markedHi => p.markedHiId
  | .quotaLo => p.quotaLoId
  | .quotaHi => p.quotaHiId

def resultWire {w : Nat} (g : Goal) (p : OutputPacket w) : Wire w :=
  match g with
  | .markedLo => p.results.markedLo
  | .markedHi => p.results.markedHi
  | .quotaLo => p.results.quotaLo
  | .quotaHi => p.results.quotaHi

theorem packet_goal_value {w : Nat} (g : Goal) (p : OutputPacket w) :
    decodeWire (resultWire g p)=g.value (TenStore.packetValue p.results) := by
  cases g <;> rfl

theorem output_group_pass {q : Nat} (large : 12<2^q) (r : Fin 10 → Weight) (g : Goal)
    (p : OutputPacket (q+1)) (choice : Option (Choice q))
    (chosen : choiceMeta choice=select r g.ids)
    (id : (resultId g p).val=(choiceWord large choice).val)
    (cost : parseWeight (widened_large large) (resultWire g p)=some (choiceValue choice))
    (finite : ∀ c,choice=some c → ∃ z,decodeWire c.2.score=.finite z) :
    groupCheck (widened_large large) r g.ids (resultId g p) (resultWire g p)=true := by
  unfold groupCheck
  rw [←chosen]
  cases choice with
  | none => simpa [choiceMeta,choiceWord,lit,choiceValue] using And.intro id cost
  | some pair =>
    obtain ⟨z,h⟩ := finite pair rfl
    rcases pair with ⟨i,x⟩
    change (match choiceMeta (some (i,x)) with
      | none => _
      | some (j,w) => _) = true
    simp only [choiceMeta,Option.bind_some,liftPick,h,decide_eq_true_eq]
    constructor
    · exact id
    · cases f : TenStore.signAt i <;> simpa [choiceValue,h,f,Bridge.sign,negate] using cost

theorem output_choice_meta (I : Instance) (b : Nat) (fit : InputFits I b) (g : Goal) :
    choiceMeta (g.pick (construct I b fit).winners)=
      select (fun id => componentRaw I (TenStore.componentAt id) (TenStore.signAt id)) g.ids := by
  rw [(construct_rep I b fit).winners,pick_plan,select_hits_meta]
  have e : (fun i => hitWeight (terminalAt (runArenas I b fit) i))=
      fun id => componentRaw I (TenStore.componentAt id) (TenStore.signAt id) := by
    funext id
    rw [hit_weight_canonical,WitnessIntegration.cached_scalar_value]
  rw [e]

theorem actual_output_accepted (I : Instance) (b : Nat) (fit : InputFits I b) :
    checkOutput (widened_large (global_large I b))
      (fun id => componentRaw I (TenStore.componentAt id) (TenStore.signAt id))
      (actualImage I b fit).output=true := by
  let large := global_large I b
  let out := construct I b fit
  let p := (actualImage I b fit).output
  let raw := fun id => componentRaw I (TenStore.componentAt id) (TenStore.signAt id)
  have world := construct_rep I b fit
  have info := read_output_exact large (TenStore.directorySpace I b) _ out world
  have proofGroup (g : Goal) : groupCheck (widened_large large) raw g.ids (resultId g p) (resultWire g p)=true := by
    have parsed : (parseWeight (widened_large large) (resultWire g p)).isSome=true := by
      have data := info.1
      exact (by
        cases g
        · exact data.2.2.2.2.2.2.2.2.1
        · exact data.2.2.2.2.2.2.2.2.2.1
        · exact data.2.2.2.2.2.2.2.2.2.2.1
        · exact data.2.2.2.2.2.2.2.2.2.2.2)
    have id : (resultId g p).val=(choiceWord large (g.pick out.winners)).val := by
      cases g
      · exact info.2.2.1
      · exact info.2.2.2.1
      · exact info.2.2.2.2.1
      · exact info.2.2.2.2.2
    have cost : parseWeight (widened_large large) (resultWire g p)=some (choiceValue (g.pick out.winners)) := by
      rw [packet_value_parse _ _ parsed,packet_goal_value]
      change some (g.value (TenStore.packetValue p.results))=_
      have exactResults : TenStore.packetValue p.results=out.value := info.2.1
      rw [exactResults,world.value,world.winners]
      cases g <;> rfl
    exact output_group_pass large raw g p _ (output_choice_meta I b fit g) id cost
      (fun choice found => by
        obtain ⟨r,_,gain,_,_,_⟩ := winning_finite I b fit g choice found
        exact ⟨r.gain,gain⟩)
  have h₁ := proofGroup .markedLo
  have h₂ := proofGroup .markedHi
  have h₃ := proofGroup .quotaLo
  have h₄ := proofGroup .quotaHi
  have eq : decide (p.results.empty.val=1)= (select raw quotaLow).isNone := by
    have value : (TenStore.packetValue p.results).quotaEmpty=out.value.quotaEmpty :=
      congrArg Scatter.Results.quotaEmpty info.2.1
    have h : (TenStore.packetValue p.results).quotaEmpty=(choiceMeta (Goal.quotaLo.pick out.winners)).isNone := by
      rw [value,world.value,world.winners]
      change decide (choiceValue (plan (runArenas I b fit)).value.quotaLo=.infinity)=
        (choiceMeta (plan (runArenas I b fit)).value.quotaLo).isNone
      cases e : (plan (runArenas I b fit)).value.quotaLo with
      | none => rfl
      | some hit =>
        have found : Goal.quotaLo.pick out.winners=some hit := by rw [world.winners]; exact e
        obtain ⟨r,_,gain,_,_,_⟩ := winning_finite I b fit .quotaLo hit found
        cases s : TenStore.signAt hit.1 <;> simp [choiceValue,choiceMeta,liftPick,gain,negate,s]
    rw [output_choice_meta I b fit .quotaLo] at h
    change decide (p.results.empty.val=1)=_ at h
    exact h
  have empty : p.results.empty.val=(if (select raw quotaLow).isNone then 1 else 0) := by
    have bound : p.results.empty.val≤1 := info.1.2.2.2.2.2.2.2.1
    cases e : (select raw quotaLow).isNone
    · rw [e] at eq
      have ne := of_decide_eq_false eq
      simp only [Bool.false_eq_true,if_false]
      omega
    · rw [e] at eq
      simpa only [if_true] using of_decide_eq_true eq
  unfold checkOutput
  change (groupCheck _ raw _ (resultId .markedLo p) (resultWire .markedLo p) &&
    groupCheck _ raw _ (resultId .markedHi p) (resultWire .markedHi p) &&
    groupCheck _ raw _ (resultId .quotaLo p) (resultWire .quotaLo p) &&
    groupCheck _ raw _ (resultId .quotaHi p) (resultWire .quotaHi p) && decide (_=_))=true
  have f : decide (p.results.empty.val=(if (select raw quotaLow).isNone then 1 else 0))=true :=
    decide_eq_true empty
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,f⟩

theorem gather_constructed (I : Instance) (b : Nat) (fit : InputFits I b) (ids : List (Fin 10)) :
    gatherScores I b fit ids (ids.map (routedQuery I b fit (construct I b fit) rfl))=
      some (ids.map (scoreAt I b fit)) := by
  induction ids with
  | nil => rfl
  | cons id ids ih =>
    have pass := actual_query_accepted I b fit id
    change queryCheck I _ id _ (scoreAt I b fit id)=true at pass
    simp [gatherScores,pass,ih]

theorem constructed_certificate_accepted (I : Instance) (b : Nat) (fit : InputFits I b) :
    verify I b fit (actualBits I b fit)=true := by
  unfold verify
  dsimp only
  rw [actual_roundtrip]
  dsimp only
  have h := gather_constructed I b fit (List.finRange 10)
  change gatherScores I b fit (List.finRange 10) (actualImage I b fit).queries=_ at h
  rw [h]
  dsimp only
  have costs := funext (checked_scores_actual I b fit _ _ h)
  rw [costs]
  exact actual_output_accepted I b fit

end Ohlc.WitnessCertificate

