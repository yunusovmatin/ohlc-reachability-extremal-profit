import WitnessDag.Check
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace Ohlc.Witness
open Tropical Weighted Efficient

def layerKeys (n s : Nat) : List (Ref n):=
 (List.finRange n).flatMap (fun i=>(List.finRange n).map (fun j=>Sum.inr (s,i,j)))

theorem layer_key_priority (I : Instance) (s : Nat) (key : Ref (Bridge.vertices I).length)
 (mem : key∈layerKeys (Bridge.vertices I).length s) : refPriority I key=2*N I+3+s := by
 obtain ⟨i,_,h⟩:=List.mem_flatMap.mp mem
 obtain ⟨j,_,rfl⟩:=List.mem_map.mp h
 rfl

theorem zero_priority_bound (I : Instance) (key : ZeroKey (Bridge.vertices I).length) :
 refPriority I (.inl key)≤2*N I+2 := by
 have bound : zeroRank I key.finish≤2*N I+1:=Bridge.index_rank_bound I key.finish
 simp only [refPriority,keyPriority]
 split <;> omega

theorem pool_keys_sorted (I : Instance) (pool : Pool (Bridge.vertices I).length) :
 (poolKeys (zeroRank I) pool).Pairwise (fun a b=>refPriority I a≤refPriority I b) := by
 have base : ((rawOrder (zeroRank I)).map (Sum.inl (β:=Nat×Bridge.Index I×Bridge.Index I))).Pairwise
  (fun a b=>refPriority I a≤refPriority I b):=by
  rw [List.pairwise_map]
  exact raw_order_sorted (zeroRank I)
 have indices : (List.range pool.layers.length).Pairwise (fun a b=>2*N I+3+a≤2*N I+3+b):=
  List.pairwise_lt_range.imp (by intro a b h;omega)
 have layers:=blocks_sorted (fun s=>2*N I+3+s) (refPriority I) (List.range pool.layers.length)
  (layerKeys (Bridge.vertices I).length) indices (fun s _=>layer_key_priority I s)
 apply List.pairwise_append.mpr
 refine ⟨base,layers,?_⟩
 intro a ha b hb
 obtain ⟨key,_,rfl⟩:=List.mem_map.mp ha
 obtain ⟨s,_,mem⟩:=List.mem_flatMap.mp hb
 have bound:=zero_priority_bound I key
 have stage:=layer_key_priority I s b mem
 rw [stage];omega

theorem checked_join_earlier (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length)
 (checked : checkPool I c pad neg pool=true) (key : Ref (Bridge.vertices I).length)
 (node : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length)) (found : pool.lookup key=some node)
 (l r : Ref (Bridge.vertices I).length) (join : node.instruction=.join l r) :
 Earlier l key (poolKeys (zeroRank I) pool) ∧ Earlier r key (poolKeys (zeroRank I) pool) := by
 have good:=((check_pool_iff I c pad neg pool).mp checked) key node found
 simp only [Good,join] at good
 cases ha : pool.lookup l with
 | none=>simp [ha] at good
 | some a=>
  cases hb : pool.lookup r with
  | none=>simp [ha,hb] at good
  | some b=>
   rw [ha,hb] at good
   have sorted:=pool_keys_sorted I pool
   exact ⟨rank_earlier _ _ sorted l key (pool_keys_cover (zeroRank I) pool l a ha) (pool_keys_cover (zeroRank I) pool key node found) good.1,
    rank_earlier _ _ sorted r key (pool_keys_cover (zeroRank I) pool r b hb) (pool_keys_cover (zeroRank I) pool key node found) good.2.1⟩

theorem checked_original_leaf (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length)
 (checked : checkPool I c pad neg pool=true) (key : Ref (Bridge.vertices I).length)
 (node : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length)) (found : pool.lookup key=some node)
 (e : Code) (leaf : node.instruction=.edge e) : e∈paddedCandidates I c ∧ Bridge.Legal I c pad e := by
 have good:=((check_pool_iff I c pad neg pool).mp checked) key node found
 simp only [Good,leaf] at good
 exact ⟨Bridge.legal_finite I c pad e good.1,good.1⟩
end Ohlc.Witness
