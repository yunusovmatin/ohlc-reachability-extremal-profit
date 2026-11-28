import Ohlc.BridgeWalk
import Ohlc.BridgeRelation

set_option autoImplicit false
namespace Ohlc
namespace Bridge
open Weighted Tropical

def EdgeRel (I : Instance) (c : Component) (pad neg : Bool) (t : Nat)
    (i j : Index I) (z : Int) : Prop :=
  ∃ e, Legal I c pad e ∧ source I e=decode I i ∧ target I e=decode I j ∧
    resource e=t ∧ z=sign neg (weight I e)

def edgeValue (I : Instance) (c : Component) (pad neg : Bool) (t : Nat)
    (i j : Index I) (e : Code) : Weight :=
  if Legal I c pad e ∧ source I e=decode I i ∧ target I e=decode I j ∧ resource e=t
  then .finite (sign neg (weight I e)) else .infinity

def adjacency (I : Instance) (c : Component) (pad neg : Bool) (t : Nat) : Matrix (vertices I).length :=
  fun i j => aggregate (paddedCandidates I c) (edgeValue I c pad neg t i j)

theorem edge_value_represents (I : Instance) (c : Component) (pad neg : Bool) (t : Nat)
    (i j : Index I) (e : Code) :
    Represents (edgeValue I c pad neg t i j e)
      (fun z => Legal I c pad e ∧ source I e=decode I i ∧ target I e=decode I j ∧
        resource e=t ∧ z=sign neg (weight I e)) := by
  unfold edgeValue
  split
  · rename_i good
    exact ⟨⟨good.1,good.2.1,good.2.2.1,good.2.2.2,rfl⟩,fun z hz => by omega⟩
  · rename_i bad
    intro z hz
    exact bad ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1⟩

theorem adjacency_represents (I : Instance) (c : Component) (pad neg : Bool) (t : Nat)
    (i j : Index I) : Represents (adjacency I c pad neg t i j) (EdgeRel I c pad neg t i j) := by
  have h := aggregate_represents (paddedCandidates I c) (edgeValue I c pad neg t i j)
    (fun e z => Legal I c pad e ∧ source I e=decode I i ∧ target I e=decode I j ∧
      resource e=t ∧ z=sign neg (weight I e))
    (fun e _ => edge_value_represents I c pad neg t i j e)
  apply represents_congr _ _ _ _ h
  intro z
  rw [family_support_iff]
  exact ⟨fun ⟨e,_,good⟩ => ⟨e,good⟩,
    fun ⟨e,good⟩ => ⟨e,legal_finite I c pad e good.1,good⟩⟩

theorem edge_relation_reach (I : Instance) (c : Component) (pad neg : Bool) (t : Nat)
    {i j : Index I} {z : Int} (edge : EdgeRel I c pad neg t i j z) :
    Reach I c pad neg (decode I i) (decode I j) t z := by
  obtain ⟨e,legal,src,dst,res,rfl⟩ := edge
  have h := reach_edge I c pad neg e legal
  simpa only [src,dst,res] using h

theorem zero_ranked (I : Instance) (c : Component) (pad neg : Bool) :
    Ranked (adjacency I c pad neg 0) (fun i => rank I (decode I i)) := by
  intro i j w entry
  have h := adjacency_represents I c pad neg 0 i j
  rw [entry] at h
  obtain ⟨e,legal,src,dst,res,_⟩ := h.1
  have h := zero_code_rank I e res
  simpa only [src,dst] using h

theorem index_rank_bound (I : Instance) (i : Index I) : rank I (decode I i)≤2*N I+1 :=
  Algorithm.vertex_rank_bound I _ (decode_valid I i)

end Bridge
end Ohlc
