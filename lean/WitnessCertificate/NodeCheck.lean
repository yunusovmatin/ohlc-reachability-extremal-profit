import WitnessCertificate.PoolLookup
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Witness Weighted Efficient Tropical

def decodedNode {n : Nat} (d : Nat) (cells : List (Cell n)) (key : Ref n) : Cell n :=
  (decodedLookup d cells key).join

def decodedKeys (I : Instance) (d : Nat) : List (Ref (Bridge.vertices I).length) :=
  (rawOrder (zeroRank I)).map Sum.inl ++
    (List.range d).flatMap (layerKeys (Bridge.vertices I).length)

theorem decoded_keys_eq (I : Instance) (p : Pool (Bridge.vertices I).length) :
    decodedKeys I p.layers.length=poolKeys (zeroRank I) p := rfl

theorem decoded_node_exact {n : Nat} (p : Pool n) (key : Ref n) :
    decodedNode p.layers.length (poolImage p) key=p.lookup key := by
  by_cases good : InStages p.layers.length key
  · rw [decodedNode,decoded_pool_lookup p key good]
    rfl
  · have empty : p.lookup key=none := by
      cases h : p.lookup key with
      | none => rfl
      | some x => exact False.elim (good (lookup_stages p key x h))
    simp [decodedNode,decodedLookup,good,empty]

/-- Local node checks on the decoded flat pool. The query dimensions and
    terminal root checks belong to the calling verifier. -/
def checkDecodedNodes (I : Instance) (c : Component) (pad neg : Bool) (d : Nat)
    (cells : List (Cell (Bridge.vertices I).length)) : Bool :=
  let lookup := decodedNode d cells
  (decodedKeys I d).all (fun key =>
    match decodedLookup d cells key with
    | none => false
    | some none => true
    | some (some x) => checkNode I c pad neg (refPriority I) lookup key x)

theorem decoded_node_check_exact (I : Instance) (c : Component) (pad neg : Bool)
    (p : Pool (Bridge.vertices I).length) :
    checkDecodedNodes I c pad neg p.layers.length (poolImage p)=checkPool I c pad neg p := by
  unfold checkDecodedNodes checkPool
  rw [decoded_keys_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  have each : ∀key∈poolKeys (zeroRank I) p, InStages p.layers.length key := by
    intro key mem
    rw [poolKeys,List.mem_append] at mem
    rcases mem with first | later
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp first
      trivial
    · obtain ⟨s,ms,rest⟩ := List.mem_flatMap.mp later
      obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp rest
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp rest
      exact List.mem_range.mp ms
  have eq : decodedNode p.layers.length (poolImage p)=p.lookup := funext (decoded_node_exact p)
  constructor <;> intro check key mem
  · have h := check key mem
    rw [decoded_pool_lookup _ _ (each key mem),eq] at h
    cases e : p.lookup key <;> simp only [e] at h <;> first | rfl | exact h
  · rw [decoded_pool_lookup _ _ (each key mem),eq]
    have h := check key mem
    cases e : p.lookup key <;> simp only [e] at h <;> first | rfl | exact h

theorem decoded_keys_cover (I : Instance) (d : Nat) (key : Ref (Bridge.vertices I).length)
    (stages : InStages d key) : key∈decodedKeys I d := by
  cases key with
  | inl k =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨k,raw_order_all (zeroRank I) k,rfl⟩)
  | inr k =>
    rcases k with ⟨s,i,j⟩
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨s,List.mem_range.mpr stages,
      List.mem_flatMap.mpr ⟨i,fin_range_complete i,List.mem_map.mpr ⟨j,fin_range_complete j,rfl⟩⟩⟩

theorem decoded_checks_attain (I : Instance) (c : Component) (pad neg : Bool) (d : Nat)
    (cells : List (Cell (Bridge.vertices I).length))
    (pass : checkDecodedNodes I c pad neg d cells=true)
    (i j : Bridge.Index I) (budget : Nat) (r : RootClaim (Bridge.vertices I).length)
    (root : checkFiniteRoot (decodedNode d cells) i j budget r=true) :
    Bridge.Reach I c pad neg (Bridge.decode I i) (Bridge.decode I j) budget r.root.gain := by
  obtain ⟨node,found,left,right,count,_,gain⟩ := (check_finite_root_iff _ _ _ _ _).mp root
  have every : ∀ key x,decodedNode d cells key=some x →
      Good I c pad neg (refPriority I) (decodedNode d cells) key x := by
    intro key x hx
    have stage : InStages d key := by
      by_cases h : InStages d key
      · exact h
      · simp [decodedNode,decodedLookup,h] at hx
    have real : decodedLookup d cells key=some (some x) := by
      cases e : decodedLookup d cells key with
      | none => simp [decodedNode,e] at hx
      | some v =>
        have eq : v=some x := by simpa [decodedNode,e] using hx
        rw [eq]
    unfold checkDecodedNodes at pass
    have h := List.all_eq_true.mp pass key (decoded_keys_cover I d key stage)
    rw [real] at h
    exact (check_node_iff I c pad neg _ _ _ _).mp h
  have h := checked_nodes_sound I c pad neg (refPriority I) (decodedNode d cells) every _ _ found
  simpa only [left,right,count,gain] using h

end Ohlc.WitnessCertificate

