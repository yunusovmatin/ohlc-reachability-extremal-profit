import WitnessCertificate.Format
set_option autoImplicit false
set_option maxRecDepth 8192
set_option cleanup.letToHave false
namespace Ohlc.WitnessCertificate
open Storage Bit Arena Weighted Tropical Witness WitnessSchedule WitnessFinish WitnessIntegration MatrixStore
attribute [local irreducible] construct ProvenancePass.complete WitnessIntegration.sourceOf loadPrepared

def widenResults {q : Nat} (large : 12<2^q) (p : TenStore.ResultPacket q) : TenStore.ResultPacket (q+1) :=
  ⟨canonicalWire large p.markedLo,canonicalWire large p.markedHi,
    canonicalWire large p.quotaLo,canonicalWire large p.quotaHi,
    bitWord (widened_large large) (decide (p.empty.val=1))⟩

theorem widen_results_value {q : Nat} (large : 12<2^q) (p : TenStore.ResultPacket q) :
    TenStore.packetValue (widenResults large p)=TenStore.packetValue p := by
  unfold TenStore.packetValue widenResults
  simp only [canonical_wire_value]
  by_cases h : p.empty.val=1 <;> simp [h,bitWord,lit]

def readOutput {q : Nat} (large : 12<2^q) (sp : 14<2^q) (out : World q) : OutputPacket (q+1) :=
  let h := loadPrepared out.output out.ref sp
  let p := TenStore.readPacket out.output large h.value.count
  let room := widened_large large
  ⟨lit room 1 (by decide),⟨q+1,Nat.lt_two_pow_self⟩,lit room 10 (by decide),
    widen h.value.zero,widen h.value.one,widen h.value.labels,widen h.value.start,widenResults large p.value⟩

theorem read_output_exact {q : Nat} (large : 12<2^q) (space : 22<2^q) (a : Arenas q) (out : World q)
    (rep : WorldRep space a out) :
    let p := readOutput large (by omega) out
    OutputOK (widened_large large) p ∧ TenStore.packetValue p.results=out.value ∧
    p.markedLoId.val=(choiceWord large out.winners.markedLo).val ∧
    p.markedHiId.val=(choiceWord large out.winners.markedHi).val ∧
    p.quotaLoId.val=(choiceWord large out.winners.quotaLo).val ∧
    p.quotaHiId.val=(choiceWord large out.winners.quotaHi).val := by
  obtain ⟨dir,score,root,dr,results⟩ := rep.storage
  obtain ⟨wire,wireRep,val⟩ := results
  have wordBound (w : Option (Choice q)) : (choiceWord large w).val≤10 := by
    cases w with
    | none => change 10≤10; decide
    | some pair => exact Nat.le_of_lt pair.1.isLt
  have emptyBound : (widenResults large wire).empty.val≤1 := by
    change (if decide (wire.empty.val=1) then 1 else 0)≤1
    split <;> omega
  dsimp only [readOutput]
  rw [load_prepared_exact _ _ _ _ root]
  dsimp only [WitnessFinish.outputFields]
  change _ ∧ TenStore.packetValue (widenResults large (TenStore.readPacket out.output large score).value)=out.value ∧ _
  rw [TenStore.read_packet_exact _ _ _ _ wireRep,widen_results_value,val,rep.value,rep.winners]
  refine ⟨⟨rfl,rfl,rfl,wordBound _,wordBound _,wordBound _,wordBound _,emptyBound,?_,?_,?_,?_⟩,
    rfl,rfl,rfl,rfl,rfl⟩ <;> simp only [widenResults,parse_canonical_wire,Option.isSome_some]

theorem stored_directory_valid (I : Instance) (b : Nat) (fit : InputFits I b) :
    let out := construct I b fit
    let f := (loadPrepared out.output out.ref (StoredPreparation.record_space I b)).value
    TenStore.ValidDirectory out.output (TenStore.directorySpace I b) f.vertices := by
  let out := construct I b fit
  obtain ⟨dir,score,node,rep,_⟩ := (construct_rep I b fit).storage
  have h := load_prepared_exact out.output out.ref (StoredPreparation.record_space I b) _ node
  dsimp only
  rw [h]
  exact ⟨_,rep⟩

def routedQueryId (I : Instance) (b : Nat) (fit : InputFits I b)
    (out : World (globalWidth I b)) (eq : out=construct I b fit) (i : Fin 10) : Fin 10 :=
  let f := (loadPrepared out.output out.ref (StoredPreparation.record_space I b)).value
  (TenStore.readEntry out.output (TenStore.directorySpace I b) f.vertices i
    (by subst out; exact stored_directory_valid I b fit)).value.1

theorem routed_query_id (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
    routedQueryId I b fit (construct I b fit) rfl i=i := by
  let out := construct I b fit
  let f := (loadPrepared out.output out.ref (StoredPreparation.record_space I b)).value
  obtain ⟨dir,score,node,rep,_⟩ := (construct_rep I b fit).storage
  have eq : f.vertices=dir := congrArg StoredPreparation.Fields.vertices (load_prepared_exact _ _ _ _ node)
  have r : TenStore.DirectoryRep out.output (TenStore.directorySpace I b) f.vertices (boundaryRefs (runArenas I b fit)) := by
    rw [eq]
    exact rep
  exact congrArg Prod.fst (TenStore.read_entry_exact _ _ _ i (stored_directory_valid I b fit) _ r)

def routedQuery (I : Instance) (b : Nat) (fit : InputFits I b)
    (out : World (globalWidth I b)) (eq : out=construct I b fit) (i : Fin 10) : QueryImage (globalWidth I b+1) :=
  readConstructed I b fit out eq (routedQueryId I b fit out eq i)

theorem routed_query_eq (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
    routedQuery I b fit (construct I b fit) rfl i=readConstructed I b fit (construct I b fit) rfl i := by
  unfold routedQuery
  rw [routed_query_id]

def actualImage (I : Instance) (b : Nat) (fit : InputFits I b) : CertificateImage (globalWidth I b+1) :=
  let out := construct I b fit
  ⟨readOutput (global_large I b) (StoredPreparation.record_space I b) out,
    (List.finRange 10).map (routedQuery I b fit out rfl)⟩

def actualBits (I : Instance) (b : Nat) (fit : InputFits I b) : List Bool :=
  serialize (actualImage I b fit)

theorem query_image_valid (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
    GoodImage (widened_large (global_large I b)) i (routedQuery I b fit (construct I b fit) rfl i) := by
  rw [routed_query_eq]
  let a := readConstructed I b fit (construct I b fit) rfl i
  have h := constructed_query_exact I b fit i
  refine ⟨⟨h.identity,h.component,h.sign,h.padding,?_⟩,?_,?_⟩
  · rw [h.dimension,h.root]
    rfl
  · rw [h.dimension]
    exact h.length
  · rw [h.dimension,h.pool]
    rfl

end Ohlc.WitnessCertificate
