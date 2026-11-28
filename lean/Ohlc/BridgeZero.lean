import Ohlc.BridgeAdjacency

set_option autoImplicit false
namespace Ohlc
namespace Bridge
open Weighted Tropical

def zero (I : Instance) (c : Component) (pad neg : Bool) : Matrix (vertices I).length :=
  boundedClosure (adjacency I c pad neg 0) (2*N I+1)

theorem zero_matrix_semantics (I : Instance) (c : Component) (pad neg : Bool) (i j : Index I) :
    Represents (zero I c pad neg i j)
      (fun z => ∃ t, MatrixWalk (adjacency I c pad neg 0) i t j z) :=
  closure_represents _ _ _ (zero_ranked I c pad neg) (index_rank_bound I) i j

theorem zero_idempotent (I : Instance) (c : Component) (pad neg : Bool) :
    product (zero I c pad neg) (zero I c pad neg)=zero I c pad neg :=
  closure_idempotent _ _ _ (zero_ranked I c pad neg) (index_rank_bound I)

theorem zero_relation_reach (I : Instance) (c : Component) (pad neg : Bool)
    {i j : Index I} {t : Nat} {z : Int} (walk : RelWalk (EdgeRel I c pad neg 0) i t j z) :
    Reach I c pad neg (decode I i) (decode I j) 0 z := by
  induction walk with
  | nil => exact reach_nil I c pad neg _
  | cons edge tail ih =>
    simpa using reach_append I c pad neg (edge_relation_reach I c pad neg 0 edge) ih

theorem zero_relation_rank (I : Instance) (c : Component) (pad neg : Bool)
    {i j : Index I} {t : Nat} {z : Int} (walk : RelWalk (EdgeRel I c pad neg 0) i t j z) :
    rank I (decode I i)+t≤rank I (decode I j) := by
  induction walk with
  | nil => omega
  | @cons i k j t x y edge tail ih =>
    obtain ⟨e,_,src,dst,res,_⟩ := edge
    have h := zero_code_rank I e res
    rw [src,dst] at h
    omega

theorem walk_zero_relation (I : Instance) (c : Component) (pad neg : Bool)
    {u v : Vertex} {es : List Code} {count : Nat} {w : Int}
    (walk : Walk I (Legal I c pad) u es v count w) (hz : count=0)
    (i j : Index I) (src : decode I i=u) (dst : decode I j=v) :
    ∃ t, RelWalk (EdgeRel I c pad neg 0) i t j (sign neg w) := by
  induction walk generalizing i j with
  | nil =>
    have eq := decode_injective I i j (src.trans dst.symm)
    subst j
    exact ⟨0,by rw [sign_zero]; exact .nil i⟩
  | @cons e es v count w edge tail ih =>
    have he : resource e=0 := by omega
    have ht : count=0 := by omega
    let k := encode I (target I e) (legal_target I c pad e edge)
    have hk : decode I k=target I e := decode_encode I _ _
    obtain ⟨t,rest⟩ := ih ht k j hk dst
    refine ⟨t+1,?_⟩
    rw [sign_add]
    exact .cons ⟨e,edge,src.symm,hk.symm,he,rfl⟩ rest

theorem zero_represents (I : Instance) (c : Component) (pad neg : Bool) (i j : Index I) :
    Represents (zero I c pad neg i j)
      (Reach I c pad neg (decode I i) (decode I j) 0) := by
  have h := aggregate_represents (List.range (2*N I+1+1))
    (fun t => power (adjacency I c pad neg 0) t i j)
    (fun t z => RelWalk (EdgeRel I c pad neg 0) i t j z)
    (fun t _ => relation_power _ _ (adjacency_represents I c pad neg 0) t i j)
  apply represents_congr _ _ _ _ h
  intro z
  rw [family_support_iff]
  constructor
  · rintro ⟨t,_,walk⟩
    exact zero_relation_reach I c pad neg walk
  · rintro ⟨es,w,walk,rfl⟩
    obtain ⟨t,rel⟩ := walk_zero_relation I c pad neg walk rfl i j rfl rfl
    have h := zero_relation_rank I c pad neg rel
    have bound := index_rank_bound I j
    exact ⟨t,List.mem_range.mpr (by omega),rel⟩

end Bridge
end Ohlc
