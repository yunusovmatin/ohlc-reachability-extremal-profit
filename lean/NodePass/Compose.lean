import NodePass.Traversal
import NodePass.Loop
import NodePass.RankPrep
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace Ohlc.NodePass
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier Preparation PrepareBit GraphBit Arithmetic

def coreWork {n : Nat} (N w d : Nat) (rs : Vector Nat n)
    (cells : List (Cell n)) (leaf : Code → Nat → Nat → Nat → Int → BitWork Bool) : BitWork Bool :=
  let ks := keysWork (parserWidth w) rs d
  let r := walkWork w d cells
    (fun key v => localWork N w d rs cells (fun e v => leaf e v.start.val v.finish.val v.count v.gain) key v v.instruction) ks.value
  ⟨r.value,ks.bitOperations+r.bitOperations+16*fee (parserWidth w)⟩

theorem core_cast {n m : Nat} (eq : n=m) (N w d : Nat) (rs : Vector Nat n)
    (cells : List (Cell m)) (leaf : Code → Nat → Nat → Nat → Int → BitWork Bool) :
    coreWork N w d rs (cast (congrArg (fun n => List (Cell n)) eq.symm) cells) leaf =
    coreWork N w d (cast (congrArg (Vector Nat) eq) rs) cells leaf := by
  subst m
  rfl

theorem core_value (I : Instance) (b : Nat) (fit : InputFits I b)
    (C : Cache I) (c : Component) (pad neg : Bool) (w d : Nat)
    (rs : Vector Nat (Bridge.vertices I).length) (ranks : ∀ i : Bridge.Index I, rs[i]=zeroRank I i)
    (cells : List (Cell (Bridge.vertices I).length)) :
    (coreWork (N I) w d rs cells (leafWork I C c pad neg w (candidatesBits I C c).value (Bridge.vertices I))).value=
      checkDecodedNodes I c pad neg d cells := by
  have rankEq : (fun i : Bridge.Index I => rs[i])=zeroRank I := funext ranks
  simp only [coreWork,walk_work_value,keys_work_value,rankEq,keys_match]
  unfold checkDecodedNodes
  apply List.all_congr rfl
  intro key
  cases h : decodedLookup d cells key with
  | none => rfl
  | some x =>
    cases x with
    | none => rfl
    | some v =>
      dsimp only
      apply local_work_value I c pad neg w d rs ranks cells
      intro e node
      rw [leaf_work_iff I b fit]
      simp only [List.getElem?_eq_getElem node.start.isLt,List.getElem?_eq_getElem node.finish.isLt,
        Option.some.injEq,Bridge.decode,Fin.getElem_fin]
      exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b.symm,c.symm,d,e⟩,fun ⟨a,b,c,d,e⟩ => ⟨a,b.symm,c.symm,d,e⟩⟩

def frontNodes (I : Instance) (b : Nat) (c : Component) (pad neg : Bool)
    (w d : Nat) (cells : List (Cell (Bridge.vertices I).length)) : BitWork Bool :=
  let cache := cacheBits I
  let vs := indexedVertices I b cache.value
  let rs := rankListBits I b cache.value vs.value
  let packed := packRanks vs.value rs.value (rank_list_length I b cache.value vs.value)
  let cs := candidatesBits I cache.value c
  let size := congrArg List.length (indexed_vertices_agree I b cache.value)
  let body := coreWork (N I) w d packed
    (cast (congrArg (fun n => List (Cell n)) size.symm) cells)
    (leafWork I cache.value c pad neg w cs.value vs.value)
  ⟨body.value,cache.bitOperations+vs.bitOperations+rs.bitOperations+cs.bitOperations+
    (32*vs.value.length+32)*fee (parserWidth w)+body.bitOperations⟩

theorem packed_rank_at (I : Instance) (b : Nat) (C : Cache I) (vs : List Vertex)
    (eq : vs=Bridge.vertices I) (i : Bridge.Index I) :
    (cast (congrArg (fun a : List Vertex => Vector Nat a.length) eq)
      (packRanks vs (rankListBits I b C vs).value (rank_list_length I b C vs)))[i]=zeroRank I i := by
  subst vs
  change (packRanks (Bridge.vertices I) (rankListBits I b C (Bridge.vertices I)).value (rank_list_length I b C (Bridge.vertices I)))[i]=_
  rw [packed_rank_list_value,ranks_work_value]
  simp [Preparation.ranks,zeroRank,Bridge.decode,rank_agrees]

theorem front_nodes_value (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w d : Nat) (cells : List (Cell (Bridge.vertices I).length)) :
    (frontNodes I b c pad neg w d cells).value=checkDecodedNodes I c pad neg d cells := by
  unfold frontNodes
  dsimp only
  have e := indexed_vertices_agree I b (cacheBits I).value
  rw [core_cast (congrArg List.length e)]
  have pos : leafWork I (cacheBits I).value c pad neg w (candidatesBits I (cacheBits I).value c).value
    (indexedVertices I b (cacheBits I).value).value =
    leafWork I (cacheBits I).value c pad neg w (candidatesBits I (cacheBits I).value c).value (Bridge.vertices I) :=
    congrArg _ e
  rw [pos]
  apply core_value I b fit
  intro i
  exact packed_rank_at I b _ _ e i

end Ohlc.NodePass

