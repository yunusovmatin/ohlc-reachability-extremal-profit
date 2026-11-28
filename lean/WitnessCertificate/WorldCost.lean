import WitnessCertificate.QueryCost
import WitnessCertificate.Buffer
set_option autoImplicit false
set_option maxRecDepth 8192
set_option cleanup.letToHave false
set_option maxHeartbeats 800000
namespace Ohlc.WitnessCertificate
open Storage Bit Arena Weighted Tropical Total Witness WitnessSchedule WitnessFinish WitnessIntegration MatrixStore
attribute [local irreducible] construct ProvenancePass.complete WitnessIntegration.sourceOf loadPrepared

def arenaWordsWork (I : Instance) (b : Nat) (fit : InputFits I b) (out : World (globalWidth I b))
    (eq : out=construct I b fit) (id : Fin 10) : BitWork (List (Word (globalWidth I b+1))) :=
  let a := TenStore.get out.arenas id
  let dim := (ProvenancePass.complete I b fit (TenStore.componentAt id) true (TenStore.signAt id)).dimension
  queryWordsWork a.heap (global_large I b) (StoredPreparation.record_space I b) dim id a.value
    (by subst out; exact (constructed_ready I b fit id).count)

def routedWordsWork (I : Instance) (b : Nat) (fit : InputFits I b) (out : World (globalWidth I b))
    (eq : out=construct I b fit) (i : Fin 10) : BitWork (List (Word (globalWidth I b+1))) :=
  let body := arenaWordsWork I b fit out eq (routedQueryId I b fit out eq i)
  ⟨body.value,body.bitOperations+80*fee (globalWidth I b)⟩

theorem routed_words_value (I : Instance) (b : Nat) (fit : InputFits I b) (out : World (globalWidth I b))
    (eq : out=construct I b fit) (i : Fin 10) :
    (routedWordsWork I b fit out eq i).value=queryWords (routedQuery I b fit out eq i) := by
  simp only [routedWordsWork,arenaWordsWork,query_words_work_value,routedQuery,readConstructed]

def volume (I : Instance) : Nat := ((Bridge.vertices I).length+1)^2*(ceilLog2 (I.params.K+1)+1)

theorem volume_pos (I : Instance) : 1≤volume I := by
  have a : 1≤((Bridge.vertices I).length+1)^2 := Nat.one_le_pow 2 _ (by omega)
  have b : 1≤ceilLog2 (I.params.K+1)+1 := by omega
  exact Nat.mul_le_mul a b

theorem local_dir_bound (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
    (TenStore.get (construct I b fit).arenas i).value.handles.current.dir.length.val+2≤
      6*(ceilLog2 (I.params.K+1)+1) := by
  let c := TenStore.componentAt i
  let neg := TenStore.signAt i
  let t := budget I.params c
  let r := ProvenancePass.complete I b fit c true neg
  let d := sourceOf I b fit c r (complete_room I b fit c true neg)
  have one := actual_one_root I b fit c true neg
  have root := original_query_root I b fit c true neg
  rw [construct_query_at,one.handles,root.2.2.2.1.length]
  have dep := PowerStore.depth_budget I t (budget_le_quota I.params c)
  have layer := core_layers d t
  change (core d t).pool.layers.length+2≤_
  omega

theorem routed_words_cost (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
    (routedWordsWork I b fit (construct I b fit) rfl i).bitOperations≤6000*volume I*fee (globalWidth I b) := by
  dsimp only [routedWordsWork]
  rw [routed_query_id I b fit i]
  have h := query_words_work_cost (TenStore.get (construct I b fit).arenas i).heap (global_large I b)
    (StoredPreparation.record_space I b) (ProvenancePass.complete I b fit (TenStore.componentAt i) true (TenStore.signAt i)).dimension
    i (TenStore.get (construct I b fit).arenas i).value (constructed_ready I b fit i).count
  have small := local_dir_bound I b fit i
  have s := Nat.mul_le_mul_left (900*((Bridge.vertices I).length+1)^2) small
  rw [show 900*((Bridge.vertices I).length+1)^2*(6*(ceilLog2 (I.params.K+1)+1))=5400*volume I by
    unfold volume
    rw [←show (900*6:Nat)=5400 by decide]
    ac_rfl] at s
  have eq := (ProvenancePass.complete I b fit (TenStore.componentAt i) true (TenStore.signAt i)).canonical
  rw [congrArg (fun x => (x+1)^2) eq] at h
  have base := Nat.mul_le_mul_right (fee (globalWidth I b)) s
  have pos := Nat.mul_le_mul_right (fee (globalWidth I b)) (volume_pos I)
  dsimp only [arenaWordsWork]
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at h base pos ⊢
  omega

theorem routed_words_length (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
    (routedWordsWork I b fit (construct I b fit) rfl i).value.length≤150*volume I := by
  rw [routed_words_value,query_words_length]
  have a := actual_query_cell_count I b fit i
  let v := (Bridge.vertices I).length
  let k := ceilLog2 (I.params.K+1)+1
  have sq : v*v≤(v+1)^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have up := Nat.mul_le_mul_left (6*k) sq
  have norm : 6*k*((v+1)^2)=6*volume I := by change _=6*((v+1)^2*k); ac_rfl
  rw [norm] at up
  have p := volume_pos I
  have s := Nat.le_trans a up
  omega

def wordsWork (I : Instance) (b : Nat) (fit : InputFits I b)
    (out : World (globalWidth I b)) (eq : out=construct I b fit) : BitWork (List (Word (globalWidth I b+1))) :=
  let q := globalWidth I b
  let front := outputFields (readOutput (global_large I b) (StoredPreparation.record_space I b) out)
  let ids := enumWork q 10
  let body := flatWork q (routedWordsWork I b fit out eq) ids.value
  let all := appendWork q front body.value
  ⟨all.value,ids.bitOperations+body.bitOperations+all.bitOperations+320*fee q⟩

theorem words_work_value (I : Instance) (b : Nat) (fit : InputFits I b) :
    (wordsWork I b fit (construct I b fit) rfl).value=certificateWords (actualImage I b fit) := by
  simp only [wordsWork,append_work_value,flat_work_value,enum_work_value,routed_words_value,certificateWords,actualImage]
  rw [List.flatMap_map]

theorem words_work_cost (I : Instance) (b : Nat) (fit : InputFits I b) :
    (wordsWork I b fit (construct I b fit) rfl).bitOperations≤80000*volume I*fee (globalWidth I b) := by
  let q := globalWidth I b
  let en := enumWork q 10
  have c := flat_work_cost q (routedWordsWork I b fit (construct I b fit) rfl) en.value
    (6000*volume I) (150*volume I) (fun i _ => routed_words_cost I b fit i) (fun i _ => routed_words_length I b fit i)
  have l : en.value.length=10 := by rw [enum_work_value,List.length_finRange]
  rw [l] at c
  dsimp only [wordsWork]
  rw [append_work_cost,output_fields_length]
  change 124*fee q+(flatWork q (routedWordsWork I b fit (construct I b fit) rfl) en.value).bitOperations+
    132*fee q+320*fee q≤80000*volume I*fee q
  have s : (6000*volume I+8*(150*volume I)+16)*10+4=72000*volume I+164 := by omega
  rw [s,Nat.add_mul] at c
  have p := Nat.mul_le_mul_right (fee q) (volume_pos I)
  simp only [Nat.mul_assoc,Nat.one_mul] at c p ⊢
  omega

end Ohlc.WitnessCertificate
