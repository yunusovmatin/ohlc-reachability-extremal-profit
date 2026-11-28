import ChargedGraph
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace Ohlc.ChargedProducer
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

def countCached (I : Instance) (w : Nat) : BitWork Nat := countInput w I.bars

theorem count_cached_exact (I : Instance) (b w : Nat) (same : w=globalWidth I b) :
    countCached I w=countInput (globalWidth I b) I.bars := by subst w; rfl

def assembleStartAt (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (width : w=globalWidth I b)
    (input : Action (globalWidth I b) (Word (globalWidth I b) × Int))
    (input_eq : input=observeInput I b fit)
    (pdata : ParameterData) (pdata_eq : pdata=originalParameters I)
    (params : ParameterStage input.heap (global_large I b) pdata)
    (count : BitWork Nat) (count_eq : count=countInput (globalWidth I b) I.bars)
    (read : BitWork ParameterData) (read_eq : read=getParameters params.result.heap (global_large I b) params.result.value) :
    StartStage I b fit :=
  ⟨⟨⟨input.value.1,params.result.value,read.value⟩,params.result.heap,
      input.bitOperations+count.bitOperations+params.result.bitOperations+read.bitOperations+24*fee w⟩,
    by change read.value=originalParameters I; rw [read_eq,get_parameters_value _ _ _ _ params.represented,pdata_eq],
    by exact congrArg Prod.fst (congrArg Action.value input_eq),
    by
      have rep : PricesRep input.heap (global_large I b) input.value.1 (observedPrices I.bars) := by
        rw [input_eq]; exact observed_input_rep I b fit
      exact prices_rep_extension params.extended (global_large I b) input.value.1 _ rep,
    by change ParametersRep params.result.heap (global_large I b) params.result.value (originalParameters I)
       rw [←pdata_eq]; exact params.represented,
    by
      have ni : input.heap.next=1+4*N I := by rw [input_eq,observed_input_next]
      rw [params.next_eq,ni]; omega,
    by
      have wi : input.heap.allocatedWords=20*N I := by rw [input_eq,observed_input_words]
      rw [params.words_eq,wi],
    by rw [←input_eq]; exact params.extended,
    by
      have obs : input.bitOperations≤(223*N I+22)*fee (globalWidth I b) := by
        rw [input_eq]; exact observed_input_cost_raw I b fit
      have ps:=params.charge
      have cc : count.bitOperations=(3*N I+2)*fee (globalWidth I b) := by rw [count_eq,count_input_cost]; rfl
      have rr : read.bitOperations=24*fee (globalWidth I b) := by rw [read_eq,get_parameters_cost]
      rw [cc,rr,width]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *; omega⟩

theorem assemble_start_at_exact (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (width : w=globalWidth I b) (input : Action (globalWidth I b) (Word (globalWidth I b) × Int))
    (input_eq : input=observeInput I b fit) (pdata : ParameterData) (pdata_eq : pdata=originalParameters I)
    (params : ParameterStage input.heap (global_large I b) pdata)
    (count : BitWork Nat) (count_eq : count=countInput (globalWidth I b) I.bars)
    (read : BitWork ParameterData)
    (read_eq : read=getParameters params.result.heap (global_large I b) params.result.value) :
    assembleStartAt I b fit w width input input_eq pdata pdata_eq params count count_eq read read_eq =
      assembleStart I b fit input input_eq pdata pdata_eq params count count_eq read read_eq := by
  subst w
  unfold assembleStartAt assembleStart
  rfl

def parametersAt (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (data : ParameterData) (fits : ParameterFits (globalWidth I b) data)
    (room : H.next+1<2^(globalWidth I b)) : ParameterStage H (global_large I b) data := by
  let M := cast (congrArg Heap width.symm) H
  let v := @parameterStage w M (width.symm ▸ global_large I b) data (width.symm ▸ fits)
    (by subst w;exact room)
  have eq : ParameterStage M (width.symm ▸ global_large I b) data =
      ParameterStage H (global_large I b) data := by subst w; rfl
  exact cast eq v

def getParametersAt (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (p : Word (globalWidth I b)) : BitWork ParameterData :=
  @getParameters w (cast (congrArg Heap width.symm) H) (width.symm ▸ global_large I b)
    (cast (congrArg Word width.symm) p)

theorem get_parameters_at_exact (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (p : Word (globalWidth I b)) :
    getParametersAt I b w width H p=getParameters H (global_large I b) p := by
  subst w
  rfl

def startFromObservation (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (width : w=globalWidth I b)
    (input : Action (globalWidth I b) (Word (globalWidth I b) × Int))
    (source : input=observeInput I b fit) (count : BitWork Nat)
    (length : count=countInput (globalWidth I b) I.bars) : StartStage I b fit :=
  let pdata : ParameterData := ⟨I.params.E,I.params.d,I.params.K,count.value,input.value.2⟩
  have agrees : pdata=originalParameters I := by
    dsimp only [pdata]
    rw [length,source,count_input_value,observed_input_high]
    rfl
  let params := parametersAt I b w width input.heap pdata
    (by rw [agrees]; exact original_parameters_fit I b fit) (by
      have cap:=cache_linear_capacity I b
      rw [source,observed_input_next]
      omega)
  let read := getParametersAt I b w width params.result.heap params.result.value
  assembleStartAt I b fit w width input source pdata agrees params count length read
    (get_parameters_at_exact I b w width params.result.heap params.result.value)

theorem start_from_observation_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b)
    (input : Action (globalWidth I b) (Word (globalWidth I b) × Int))
    (source : input=observeInput I b fit) (count : BitWork Nat)
    (length : count=countInput (globalWidth I b) I.bars) :
    startFromObservation I b fit w width input source count length=startStage I b fit := by
  subst input
  subst count
  subst w
  unfold startFromObservation startStage
  rw [assemble_start_at_exact]
  rfl

def startCached (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (same : w=globalWidth I b) : StartStage I b fit :=
  startFromObservation I b fit w same (ChargedGraph.observeCached I b fit w same)
    (ChargedGraph.observe_cached_exact I b fit w same) (countCached I w) (count_cached_exact I b w same)

theorem start_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (same : w=globalWidth I b) : startCached I b fit w same=startStage I b fit :=
  start_from_observation_exact _ _ _ _ _ _ _ _ _

def assembleRawAt (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b) (start : StartStage I b fit)
    (profiles : ProfilesStage start.result.heap (global_large I b) start.result.value.prices
      (4*start.result.value.data.count) start.result.value.data.d)
    (entry : PrefixStage profiles.result.heap (global_large I b)
      [start.result.value.data.E,start.result.value.data.E+start.result.value.data.d-1,
        start.result.value.data.E+start.result.value.data.d] profiles.result.value 120) : RawStage I b fit start :=
  ⟨⟨⟨start.result.value.prices,start.result.value.parameters,entry.result.value,
      6*(4*start.result.value.data.count)+3,start.result.value.data⟩,
      entry.result.heap,start.result.bitOperations+profiles.result.bitOperations+entry.result.bitOperations+20*fee w⟩,
    start.data_eq,rfl,
    by
      exact prices_rep_extension (@extension_trans (globalWidth I b) start.result.heap profiles.result.heap entry.result.heap profiles.extended entry.extended)
        (global_large I b) start.result.value.prices (observedPrices I.bars) start.prices_rep,
    by
      exact parameters_rep_extension (@extension_trans (globalWidth I b) start.result.heap profiles.result.heap entry.result.heap profiles.extended entry.extended)
        (global_large I b) start.result.value.parameters (originalParameters I) start.params_rep,
    by
      have plen : (observedPrices I.bars).length=4*start.result.value.data.count := by
        rw [observed_prices_length,start.data_eq]; rfl
      have pr:=profiles.represented _ start.prices_rep plen
      have er:=entry.represented _ pr
      simpa only [start.data_eq,originalParameters,rawCritical,profileValues,List.cons_append,List.nil_append] using er,
    by change 6*(4*start.result.value.data.count)+3=24*N I+3; rw [start.data_eq]; dsimp only [originalParameters]; omega,
    by rw [entry.next_eq,profiles.next_eq,start.next_eq,start.data_eq]
       simp only [originalParameters,List.length_cons,List.length_nil]; omega,
    by rw [entry.words_eq,profiles.words_eq,start.words_eq,start.data_eq]
       simp only [originalParameters,List.length_cons,List.length_nil]; omega,
    by
      exact @extension_trans (globalWidth I b) start.result.heap profiles.result.heap entry.result.heap
        profiles.extended entry.extended,
    by
      have s:=start.charge; have p:=profiles.charge; have e:=entry.charge
      have ce : start.result.value.data.count=N I := congrArg ParameterData.count start.data_eq
      have pe : (250*(4*start.result.value.data.count)+4)*fee (globalWidth I b)=
          (1000*N I+4)*fee (globalWidth I b) := by rw [ce]; congr 1; omega
      rw [pe] at p
      rw [width]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *; omega⟩

theorem assemble_raw_at_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b) (start : StartStage I b fit)
    (profiles : ProfilesStage start.result.heap (global_large I b) start.result.value.prices
      (4*start.result.value.data.count) start.result.value.data.d)
    (entry : CacheArena.PrefixStage profiles.result.heap (global_large I b)
      [start.result.value.data.E,start.result.value.data.E+start.result.value.data.d-1,
        start.result.value.data.E+start.result.value.data.d] profiles.result.value 120) :
    assembleRawAt I b fit w width start profiles entry=assembleRaw I b fit start profiles entry := by
  subst w
  unfold assembleRawAt assembleRaw
  rfl

def profilesAt (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (ptr : Word (globalWidth I b)) (n : Nat) (d : Int)
    (fit : Fits (globalWidth I b) (.finite d))
    (cursor : ProfileCursor H (global_large I b) ptr n d)
    (room : H.next+6*n<2^(globalWidth I b)) : ProfilesStage H (global_large I b) ptr n d := by
  let M := cast (congrArg Heap width.symm) H
  let ref := cast (congrArg Word width.symm) ptr
  let large : 12<2^w := width.symm ▸ global_large I b
  let v := @profilesStage w M large d (width.symm ▸ fit) n ref (by subst w; exact cursor) (by subst w;exact room)
  have eq : ProfilesStage M large ref n d=ProfilesStage H (global_large I b) ptr n d := by
    subst w
    rfl
  exact cast eq v

def entryAt (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (E d : Int) (ef : Fits (globalWidth I b) (.finite E) ∧ Fits (globalWidth I b) (.finite (E+d-1)) ∧ Fits (globalWidth I b) (.finite (E+d)))
    (df : Fits (globalWidth I b) (.finite d)) (ptr : Word (globalWidth I b)) (room : H.next+3<2^(globalWidth I b)) :
    CacheArena.PrefixStage H (global_large I b) [E,E+d-1,E+d] ptr 120 := by
  let M := cast (congrArg Heap width.symm) H
  let ref := cast (congrArg Word width.symm) ptr
  let large : 12<2^w := width.symm ▸ global_large I b
  let v := @entryBlock w M large E d (width.symm ▸ ef) (width.symm ▸ df) ref (by subst w;exact room)
  have eq : CacheArena.PrefixStage M large [E,E+d-1,E+d] ref 120=
      CacheArena.PrefixStage H (global_large I b) [E,E+d-1,E+d] ptr 120 := by
    subst w
    rfl
  exact cast eq v

def rawCached (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (width : w=globalWidth I b) (start : StartStage I b fit) : RawStage I b fit start :=
  let dfit : Fits (globalWidth I b) (.finite start.result.value.data.d) := by
    rw [start.data_eq]; exact (original_parameters_fit I b fit).2.1
  let profiles:=profilesAt I b w width start.result.heap start.result.value.prices (4*start.result.value.data.count)
    start.result.value.data.d dfit (start_profile_cursor I b fit start) (by
      have cap:=cache_linear_capacity I b
      rw [start.next_eq,start.data_eq]; dsimp only [originalParameters]; omega)
  let entry:=entryAt I b w width profiles.result.heap start.result.value.data.E start.result.value.data.d
    (by rw [start.data_eq]; exact input_entry_fit I b fit) dfit profiles.result.value (by
      have cap:=cache_linear_capacity I b
      rw [profiles.next_eq,start.next_eq,start.data_eq]; dsimp only [originalParameters]; omega)
  assembleRawAt I b fit w width start profiles entry

theorem raw_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b) (start : StartStage I b fit) :
    rawCached I b fit w width start=rawStage I b fit start := by
  subst w
  unfold rawCached rawStage
  rw [assemble_raw_at_exact]
  rfl

def assembleCompleteAt (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (width : w=globalWidth I b) (start : StartStage I b fit)
    (raw : RawStage I b fit start)
    (clip : ClipStage raw.result.heap (global_large I b) raw.result.value.raw raw.result.value.rawCount
      raw.result.value.data.E raw.result.value.data.G)
    (header : CacheHeaderStage clip.result.heap (global_large I b) (clippedRefs I b fit start raw clip)) :
    CompleteStage I b fit :=
  ⟨⟨header.result.value,header.result.heap,raw.result.bitOperations+clip.result.bitOperations+header.result.bitOperations+24*fee w⟩,
    by
      have ext : Extension raw.result.heap header.result.heap :=
        @extension_trans (globalWidth I b) raw.result.heap clip.result.heap header.result.heap clip.extended header.extended
      have represented:=clip.represented _ raw.raw_rep (raw_count_length I b fit start raw)
      have list_eq : (rawCritical (observedPrices I.bars) I.params.E I.params.d).filter
          (fun x=>decide (raw.result.value.data.E≤x ∧ x≤raw.result.value.data.G))=I.critical := by
        rw [raw.data_eq]; rfl
      rw [list_eq] at represented
      refine ⟨clippedRefs I b fit start raw clip,header.represented,?_,?_,?_,?_⟩
      · change ParametersRep header.result.heap (global_large I b) raw.result.value.parameters
          ⟨I.params.E,I.params.d,I.params.K,(buildCache I).value.size,I.globalHigh⟩
        rw [(buildCache I).value.size_eq]
        exact parameters_rep_extension ext (global_large I b) _ _ raw.params_rep
      · change PricesRep header.result.heap (global_large I b) raw.result.value.prices
          (observedPrices (buildCache I).value.bars)
        rw [(buildCache I).value.bars_eq]
        exact prices_rep_extension ext (global_large I b) _ _ raw.prices_rep
      · change PricesRep header.result.heap (global_large I b) clip.result.value.1 (buildCache I).value.critical
        rw [(buildCache I).value.critical_eq]
        exact prices_rep_extension header.extended (global_large I b) _ _ represented.1
      · change clip.result.value.2=(buildCache I).value.critical.length
        rw [(buildCache I).value.critical_eq]
        exact represented.2,
    by
      rw [get_cache_value _ _ _ _ header.represented]
      exact raw.prices_eq.trans start.prices_eq,
    by
      exact @extension_trans (globalWidth I b) (observeInput I b fit).heap start.result.heap header.result.heap
        start.extended (@extension_trans (globalWidth I b) start.result.heap raw.result.heap header.result.heap
          raw.extended (@extension_trans (globalWidth I b) raw.result.heap clip.result.heap header.result.heap clip.extended header.extended)),
    by
      have cnt:=Nat.le_trans clip.count_le (Nat.le_of_eq raw.count_eq)
      rw [header.next_eq,clip.next_eq,raw.next_eq]
      omega,
    by
      have cnt:=Nat.le_trans clip.count_le (Nat.le_of_eq raw.count_eq)
      rw [header.words_eq,clip.words_eq,raw.words_eq]
      omega,
    by
      have r:=raw.charge; have c:=clip.charge; have h:=header.charge
      have eq : (60*raw.result.value.rawCount+4)*fee (globalWidth I b)=
        (1440*N I+184)*fee (globalWidth I b) := by rw [raw.count_eq]; congr 1; omega
      rw [eq] at c
      rw [width]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *; omega⟩

theorem assemble_complete_at_exact (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (width : w=globalWidth I b) (start : StartStage I b fit) (raw : RawStage I b fit start)
    (clip : ClipStage raw.result.heap (global_large I b) raw.result.value.raw raw.result.value.rawCount
      raw.result.value.data.E raw.result.value.data.G)
    (header : CacheHeaderStage clip.result.heap (global_large I b) (clippedRefs I b fit start raw clip)) :
    assembleCompleteAt I b fit w width start raw clip header=assembleComplete I b fit start raw clip header := by
  subst w
  unfold assembleCompleteAt assembleComplete
  rfl

def clipAt (I : Instance) (b w : Nat) (width : w=globalWidth I b) (H : Heap (globalWidth I b))
    (E G : Int) (ef : Fits (globalWidth I b) (.finite E)) (gf : Fits (globalWidth I b) (.finite G))
    (n : Nat) (ptr : Word (globalWidth I b)) (cursor : PriceCursor H (global_large I b) ptr n)
    (room : H.next+n<2^(globalWidth I b)) : ClipStage H (global_large I b) ptr n E G := by
  let M := cast (congrArg Heap width.symm) H
  let ref := cast (congrArg Word width.symm) ptr
  let large : 12<2^w := width.symm ▸ global_large I b
  let v := @clippingStage w M large E G (width.symm ▸ ef) (width.symm ▸ gf) n ref
    (by subst w;exact cursor) (by subst w;exact room)
  have eq : ClipStage M large ref n E G=ClipStage H (global_large I b) ptr n E G := by
    subst w
    rfl
  exact cast eq v

def headerAt (I : Instance) (b w : Nat) (width : w=globalWidth I b) (H : Heap (globalWidth I b))
    (refs : CacheRefs (globalWidth I b)) (room : H.next+1<2^(globalWidth I b)) :
    CacheHeaderStage H (global_large I b) refs := by
  let M := cast (congrArg Heap width.symm) H
  let fields := cast (congrArg CacheRefs width.symm) refs
  let large : 12<2^w := width.symm ▸ global_large I b
  let v := @cacheHeaderStage w M large fields (by subst w; exact room)
  have eq : CacheHeaderStage M large fields=CacheHeaderStage H (global_large I b) refs := by
    subst w
    rfl
  exact cast eq v

def finishRaw (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (width : w=globalWidth I b)
    (start : StartStage I b fit) (raw : RawStage I b fit start) : CompleteStage I b fit :=
  let efit : Fits (globalWidth I b) (.finite raw.result.value.data.E) := by
    rw [raw.data_eq]; exact (original_parameters_fit I b fit).1
  let gfit : Fits (globalWidth I b) (.finite raw.result.value.data.G) := by
    rw [raw.data_eq]; exact (original_parameters_fit I b fit).2.2.2.2
  let clip:=clipAt I b w width raw.result.heap raw.result.value.data.E raw.result.value.data.G efit gfit
    raw.result.value.rawCount raw.result.value.raw (raw_price_cursor I b fit start raw) (by
      have cap:=cache_linear_capacity I b
      rw [raw.next_eq,raw.count_eq]; omega)
  let header:=headerAt I b w width clip.result.heap (clippedRefs I b fit start raw clip) (by
    have cap:=cache_linear_capacity I b
    have cnt:=Nat.le_trans clip.count_le (Nat.le_of_eq raw.count_eq)
    rw [clip.next_eq,raw.next_eq]; omega)
  assembleCompleteAt I b fit w width start raw clip header

def completeFromStart (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (width : w=globalWidth I b)
    (start : StartStage I b fit) : CompleteStage I b fit :=
  finishRaw I b fit w width start (rawCached I b fit w width start)

theorem complete_from_start_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b)
    (start : StartStage I b fit) (agrees : start=startStage I b fit) :
    completeFromStart I b fit w width start=completeStage I b fit := by
  subst start
  subst w
  unfold completeFromStart
  rw [raw_cached_exact]
  unfold finishRaw completeStage
  rw [assemble_complete_at_exact]
  rfl

def cacheCached (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (same : w=globalWidth I b) : Action (globalWidth I b) (Word (globalWidth I b)) :=
  (completeFromStart I b fit w same (startCached I b fit w same)).result

theorem cache_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (same : w=globalWidth I b) : cacheCached I b fit w same=constructCache I b fit :=
  congrArg CompleteStage.result (complete_from_start_exact I b fit w same _ (start_cached_exact I b fit w same))

end Ohlc.ChargedProducer


