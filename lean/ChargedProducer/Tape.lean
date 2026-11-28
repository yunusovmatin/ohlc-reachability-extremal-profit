import ChargedProducer.Prefix
import ChargedProducer.Cache
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc.ChargedProducer
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

def assembleProducedAt (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (width : w=globalWidth I b) (c : Component) (C : Cache I)
    (H : Heap (globalWidth I b)) (cache : Word (globalWidth I b)) (cacheRep : CacheRep I H (global_large I b) cache C)
    (read : BitWork (Context (globalWidth I b))) (readEq : read=readContext H (global_large I b) cache)
    (ctxRep : ContextRep I H (global_large I b) read.value)
    (shape : BitWork Layout) (shapeEq : shape=layoutBits (globalWidth I b) read.value.parameters.count read.value.refs.criticalCount.val c)
    (ae : shape.value=layout (N I) I.critical.length c) (small : shape.value.total<2^(globalWidth I b))
    (run : PrefixStage I b c H read.value shape.value shape.value.total (zeroWord _)) : ProducedFrom I b c C H cache := by
  have len : shape.value.total=(reference I c).length := by rw [reference_length,ae]; rfl
  have pr:=run.represented [] .nil
  have codeRep : CodesRep run.result.heap (global_large I b) run.result.value (reference I c) := by
    have eq : (reference I c).take shape.value.total++[]=reference I c := by
      rw [len,List.take_length,List.append_nil]
    exact Eq.mp (congrArg (fun xs=>CodesRep run.result.heap (global_large I b) run.result.value xs) eq) pr
  refine ⟨⟨(run.result.value,⟨shape.value.total,small⟩),run.result.heap,
    read.bitOperations+shape.bitOperations+run.result.bitOperations+48*fee w⟩,
    codeRep,len,cache_rep_extension I run.extended (global_large I b) cache C cacheRep,run.extended,
    run.next_eq.trans (congrArg (H.next+·) len),run.words_eq.trans (congrArg (fun n=>H.allocatedWords+11*n) len),?_⟩
  have rd : read.bitOperations=52*fee (globalWidth I b) := by rw [readEq,read_context_cost]
  have sh : shape.bitOperations≤100*fee (globalWidth I b) := by
    rw [shapeEq]
    have n : read.value.parameters.count=N I := congrArg ParameterData.count ctxRep.1
    have total : totalSize read.value.parameters.count read.value.refs.criticalCount.val c<2^(globalWidth I b) := by
      rw [n,ctxRep.2.2.2]
      simpa only [ae,layout] using small
    exact layout_bits_cost (global_large I b) _ _ c (by rw [n]; simp [N,Instance.bars]) total
  have cc : shape.value.total≤1401*(N I+1)^3 := by rw [len,reference_bits I C c]; exact actual_candidate_count I C c
  have kr : I.critical.length+1≤24*(N I+1) := by have h:=instance_critical_bound I; change I.critical.length≤24*N I+3 at h; omega
  have scaled:=Nat.mul_le_mul cc (Nat.mul_le_mul_left 400 kr)
  have norm : (1401*(N I+1)^3)*(400*(24*(N I+1)))=13449600*(N I+1)^4 := by
    have factor : 400*(24*(N I+1))=9600*(N I+1) := by
      rw [←Nat.mul_assoc]
    rw [factor]
    simpa only [Nat.pow_one,Nat.reduceAdd,Nat.reduceMul] using monomial_product 3 1 1401 9600 (N I+1)
  rw [norm] at scaled
  have gf:=Nat.mul_le_mul_right (fee (globalWidth I b)) scaled
  have one : 1≤(N I+1)^4:=Nat.one_le_pow _ _ (by omega)
  have of:=Nat.mul_le_mul_right (fee (globalWidth I b)) one
  have rc:=run.charge
  have total : read.bitOperations+shape.bitOperations+run.result.bitOperations+48*fee (globalWidth I b)≤13500000*(N I+1)^4*fee (globalWidth I b) := by
    rw [rd]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at sh gf of rc ⊢; omega
  have fees:=Nat.mul_le_mul_left (13500000*(N I+1)^4) (global_fee_linear I b)
  have eq : (13500000*(N I+1)^4)*(16000000*(combinedWidth I b)^2)=216000000000000*(N I+1)^4*(combinedWidth I b)^2 := by
    calc
      _=(13500000*16000000)*(N I+1)^4*(combinedWidth I b)^2 := by ac_rfl
      _=_ := rfl
  rw [eq] at fees
  simp only [width,Nat.mul_assoc] at total fees ⊢; omega

theorem assemble_produced_at_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b) (c : Component) (C : Cache I)
    (H : Heap (globalWidth I b)) (cache : Word (globalWidth I b)) (cacheRep : CacheRep I H (global_large I b) cache C)
    (read : BitWork (Context (globalWidth I b))) (readEq : read=readContext H (global_large I b) cache)
    (ctxRep : ContextRep I H (global_large I b) read.value)
    (shape : BitWork Layout) (shapeEq : shape=layoutBits (globalWidth I b) read.value.parameters.count read.value.refs.criticalCount.val c)
    (ae : shape.value=layout (N I) I.critical.length c) (small : shape.value.total<2^(globalWidth I b))
    (run : PrefixStage I b c H read.value shape.value shape.value.total (zeroWord _)) :
    assembleProducedAt I b fit w width c C H cache cacheRep read readEq ctxRep shape shapeEq ae small run=
      assembleProduced I b fit c C H cache cacheRep read readEq ctxRep shape shapeEq ae small run := by
  subst w
  unfold assembleProducedAt assembleProduced
  rfl

def contextAt (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (cache : Word (globalWidth I b)) : BitWork (Context (globalWidth I b)) :=
  let M := cast (congrArg Heap width.symm) H
  let p := cast (congrArg Word width.symm) cache
  let r := @readContext w M (width.symm ▸ global_large I b) p
  cast (congrArg (fun q=>BitWork (Context q)) width) r

theorem context_at_exact (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (cache : Word (globalWidth I b)) :
    contextAt I b w width H cache=readContext H (global_large I b) cache := by
  subst w
  rfl

def generateAt (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (width : w=globalWidth I b) (c : Component) (C : Cache I)
    (H : Heap (globalWidth I b)) (cache : Word (globalWidth I b)) (cacheRep : CacheRep I H (global_large I b) cache C)
    (room : H.next+(reference I c).length<2^(globalWidth I b)) : ProducedFrom I b c C H cache :=
  let read:=contextAt I b w width H cache
  have re : read=readContext H (global_large I b) cache := context_at_exact I b w width H cache
  have ctxRep : ContextRep I H (global_large I b) read.value := by
    rw [re]; exact read_context_rep I H (global_large I b) cache C cacheRep
  let shape:=layoutBits w read.value.parameters.count read.value.refs.criticalCount.val c
  let ae : shape.value=layout (N I) I.critical.length c := by
    rw [layout_bits_value,ctxRep.2.2.2,show read.value.parameters.count=N I from congrArg ParameterData.count ctxRep.1]
  let count : shape.value.total=(reference I c).length := by rw [reference_length,ae]; rfl
  let small : shape.value.total<2^(globalWidth I b) := by rw [count]; omega
  let run:=prefixAt I b fit w width c shape.value ae small shape.value.total H read.value ctxRep (Nat.le_refl _) (zeroWord _)
    (by rw [count]; exact room)
  assembleProducedAt I b fit w width c C H cache cacheRep read re ctxRep shape (by
    change layoutBits w read.value.parameters.count read.value.refs.criticalCount.val c=_
    rw [width]) ae small run

theorem generate_at_exact (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (width : w=globalWidth I b)
    (c : Component) (C : Cache I) (H : Heap (globalWidth I b)) (cache : Word (globalWidth I b))
    (rep : CacheRep I H (global_large I b) cache C) (room : H.next+(reference I c).length<2^(globalWidth I b)) :
    generateAt I b fit w width c C H cache rep room=generateFromStored I b fit c C H cache rep room := by
  subst w
  unfold generateAt generateFromStored
  simp only [assemble_produced_at_exact,prefix_at_exact]
  rfl

def fromHeaderAt (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (width : w=globalWidth I b) (c : Component)
    (front : Action (globalWidth I b) (Word (globalWidth I b) × IndexPacket (globalWidth I b)))
    (fe : front=executeCanonical I b fit) (header : BitWork (IndexPacket (globalWidth I b)))
    (he : header=getIndices front.heap (global_large I b) front.value.1) : StoredPrepared I b fit c :=
  let pe : header.value=(executeCanonical I b fit).value.2 := by rw [he,fe]; exact stored_header_reads I b fit
  let cacheRep : CacheRep I front.heap (global_large I b) header.value.cache (buildCache I).value := by
    rw [pe,fe]; exact (canonicalRun I b fit).cache_rep
  let prod:=generateAt I b fit w width c (buildCache I).value front.heap header.value.cache cacheRep
    (by have room : front.heap.next+4*(reference I c).length+3<2^(globalWidth I b) := by rw [fe]; exact front_room_reference I b fit c
        omega)
  let size : header.value.count.val≤32*(N I+1)^2 := by
    rw [pe]
    exact Nat.le_trans (Nat.le_of_eq (canonicalRun I b fit).count_eq) (canonical_size I)
  let dim:=global_dimension I b header.value.count.val size
  let seed:=initialStage prod.result.heap dim (by
    rw [prod.next_eq]
    have room : front.heap.next+4*(reference I c).length+3<2^(globalWidth I b) := by rw [fe]; exact front_room_reference I b fit c
    omega)
  assembleStored I b fit c front fe header he prod dim seed

theorem from_header_at_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b) (c : Component)
    (front : Action (globalWidth I b) (Word (globalWidth I b) × IndexPacket (globalWidth I b)))
    (fe : front=executeCanonical I b fit) (header : BitWork (IndexPacket (globalWidth I b)))
    (he : header=getIndices front.heap (global_large I b) front.value.1) :
    fromHeaderAt I b fit w width c front fe header he=fromStoredHeader I b fit c front fe header he := by
  unfold fromHeaderAt fromStoredHeader
  have room : front.heap.next+(reference I c).length<2^(globalWidth I b) := by
    have r : front.heap.next+4*(reference I c).length+3<2^(globalWidth I b) := by
      rw [fe];exact front_room_reference I b fit c
    omega
  have rep : CacheRep I front.heap (global_large I b) header.value.cache (buildCache I).value := by
    have pe : header.value=(executeCanonical I b fit).value.2 := by
      rw [he,fe];exact stored_header_reads I b fit
    rw [pe,fe]
    exact (canonicalRun I b fit).cache_rep
  let after (p : ProducedFrom I b c (buildCache I).value front.heap header.value.cache) := by
    have dimBound : header.value.count.val≤32*(N I+1)^2 := by
      have pe : header.value=(executeCanonical I b fit).value.2 := by
        rw [he,fe];exact stored_header_reads I b fit
      rw [pe]
      exact Nat.le_trans (Nat.le_of_eq (canonicalRun I b fit).count_eq) (canonical_size I)
    let dm := global_dimension I b header.value.count.val dimBound
    let seed := initialStage p.result.heap dm (by
      rw [p.next_eq]
      have r : front.heap.next+4*(reference I c).length+3<2^(globalWidth I b) := by
        rw [fe];exact front_room_reference I b fit c
      omega)
    exact assembleStored I b fit c front fe header he p dm seed
  exact congrArg after (generate_at_exact I b fit w width c _ front.heap header.value.cache rep room)

end Ohlc.ChargedProducer


