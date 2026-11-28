import NodePass.KeyCost
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.NodePass
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier Preparation PrepareBit GraphBit Arithmetic

def ranksFor (I : Instance) (b w : Nat) (C : Cache I) : BitWork (Vector Nat (Bridge.vertices I).length) :=
  let v := indexedVertices I b C
  let r := rankListBits I b C v.value
  let p := packRanks v.value r.value (rank_list_length I b C v.value)
  let eq := congrArg List.length (indexed_vertices_agree I b C)
  ⟨cast (congrArg (Vector Nat) eq) p,
    v.bitOperations+r.bitOperations+(32*v.value.length+32)*fee w⟩

theorem ranks_for_value (I : Instance) (b w : Nat) (C : Cache I) (i : Bridge.Index I) :
    (ranksFor I b w C).value[i]=zeroRank I i := by
  have point (vs : List Vertex) (eq : vs=Bridge.vertices I) :
      (cast (congrArg (fun a : List Vertex => Vector Nat a.length) eq)
        (packRanks vs (rankListBits I b C vs).value (rank_list_length I b C vs)))[i]=zeroRank I i := by
    subst vs
    change (packRanks (Bridge.vertices I) (rankListBits I b C (Bridge.vertices I)).value (rank_list_length I b C (Bridge.vertices I)))[i]=_
    rw [packed_rank_list_value,ranks_work_value]
    simp [Preparation.ranks,zeroRank,Bridge.decode,rank_agrees]
  exact point _ (indexed_vertices_agree I b C)

theorem ranks_for_charge (I : Instance) (b w : Nat) (fit : InputFits I b) (C : Cache I) :
    (ranksFor I b w C).bitOperations≤
      (indexedVertices I b C).bitOperations+
      26400000*(N I+1)^2*(combinedWidth I b)^2+
      (32*(32*(N I+1)^2)+32)*fee w := by
  have rank := indexed_rank_list_polynomial I b fit C
  have size := indexed_vertices_length I b C
  have packed := Nat.mul_le_mul_right (fee w) (show
    32*(indexedVertices I b C).value.length+32≤32*(32*(N I+1)^2)+32 by omega)
  exact Nat.add_le_add (Nat.add_le_add_left rank _) packed

theorem prepared_keys_exact (I : Instance) (b w d : Nat) (C : Cache I) :
    (keysWork w (ranksFor I b w C).value d).value=decodedKeys I d := by
  rw [keys_work_value,show (fun i : Bridge.Index I => (ranksFor I b w C).value[i])=zeroRank I from
    funext (ranks_for_value I b w C),keys_match]

end Ohlc.NodePass

