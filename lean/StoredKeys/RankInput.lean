import StoredKeys.Trace
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.StoredKeys
open Storage Bit Arena Weighted RankedStore Witness WitnessCertificate GuardedVerifier NodePass Efficient MatrixStore StoredPreparation

attribute [local irreducible] StoredPreparation.prepare actualOrder Bridge.vertices

theorem prepared_labels_zero (I : Instance) (c : Component) (neg : Bool) (i : Bridge.Index I) :
    (show Vector Nat (Bridge.vertices I).length from (preparedView I c neg).labels)[i]=zeroRank I i := by
  change (Arithmetic.ranksWork I (Preparation.buildCache I).value (Bridge.vertices I)).value[i.val]=_
  simp only [Arithmetic.ranks_work_value,Preparation.ranks,Vector.getElem_ofFn,
    Preparation.rank_agrees,zeroRank,Bridge.decode,Fin.getElem_fin]

theorem stored_rank_point {q n : Nat} (H : Heap q) (ref : Word q) (dim : Dimension q n)
    (values : Vector Nat n) (space : values.toList.length+2<2^q)
    (rep : RankRep H ref values.toList space 4) (i : Fin n) :
    (readRank H ref dim i).value.val=values[i] := by
  have e := congrArg (fun (v : Vector Nat n) => v[i]) (label_view_rank_rep H ref dim values space rep)
  simpa only [labelView,Fin.getElem_fin,Vector.getElem_ofFn] using e

theorem actual_rank_read (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    let prep := StoredPreparation.prepare I b fit c true neg
    let fields := loadPrepared prep.heap prep.value (record_space I b)
    let n := (Bridge.vertices I).length
    let dim := global_dimension I b n (CanonicalArena.canonical_size I)
    RankRep prep.heap fields.value.labels (preparedView I c neg).labels.toList
      (StoredPreparation.queryRankSpace I b c (preparedView I c neg)) 4 ∧
    (∀ i : Bridge.Index I, (readRank prep.heap fields.value.labels dim i).value.val=zeroRank I i) := by
  dsimp only
  let prep := StoredPreparation.prepare I b fit c true neg
  let fields := loadPrepared prep.heap prep.value (record_space I b)
  let dim := global_dimension I b (Bridge.vertices I).length (CanonicalArena.canonical_size I)
  have rep := loaded_ranks I b prep.heap prep.value c neg (StoredPreparation.prepare_rep I b fit c true neg)
  refine ⟨rep,?_⟩
  intro i
  exact (stored_rank_point prep.heap fields.value.labels dim (preparedView I c neg).labels _ rep i).trans
    (prepared_labels_zero I c neg i)


theorem actual_sorted_zero (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    let n := (Bridge.vertices I).length
    let dim := global_dimension I b n (CanonicalArena.canonical_size I)
    let out := actualOrder I b fit c neg
    IndexRep out.heap (global_large I b) dim out.value (sortRank (zeroRank I) (List.finRange n)) := by
  dsimp only
  have h := (actual_order_root I b fit c neg).1
  rw [NumericalBit.sort_value,Total.sort_work_value,NumericalBit.indices_value] at h
  have ranks : (fun i : Bridge.Index I => (show Vector Nat (Bridge.vertices I).length from (preparedView I c neg).labels)[i])=zeroRank I :=
    funext (prepared_labels_zero I c neg)
  simp only [Fin.getElem_fin] at ranks h
  let transfer := fun xs : List (Bridge.Index I) =>
    IndexRep (actualOrder I b fit c neg).heap (global_large I b)
      (global_dimension I b (Bridge.vertices I).length (CanonicalArena.canonical_size I))
      (actualOrder I b fit c neg).value xs
  exact Eq.mp (congrArg (fun f : Bridge.Index I → Nat =>
    transfer (sortRank f (List.finRange (Bridge.vertices I).length))) ranks) h

theorem actual_width_mono (I : Instance) (b : Nat) :
    fee (globalWidth I b)≤fee (parserWidth (globalWidth I b+1)) := by
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show globalWidth I b+3≤globalWidth I b+1+3 by omega) 2))
    (parser_fee_mono (globalWidth I b+1))

theorem parsed_capacity {w : Nat} (a : QueryImage w) (n : Nat) (equal : a.hdr.dimension.val=n) :
    extent n a.hdr.stages.val<2^parserWidth w := by
  have h := header_extent_width a.hdr
  change 22*extent a.hdr.dimension.val a.hdr.stages.val<_ at h
  rw [equal] at h
  omega

end Ohlc.StoredKeys



















