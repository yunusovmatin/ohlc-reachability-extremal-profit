import Ohlc.BridgeIndex

set_option autoImplicit false
namespace Ohlc
namespace Bridge
open Weighted

def sign (neg : Bool) (w : Int) : Int := if neg then -w else w
theorem sign_zero (neg : Bool) : sign neg 0=0 := by cases neg <;> rfl
theorem sign_add (neg : Bool) (x y : Int) : sign neg (x+y)=sign neg x+sign neg y := by
  cases neg <;> simp [sign] <;> omega

/-- Costs are signed only for optimisation duality; the retained graph walk has its original weight. -/
def Reach (I : Instance) (c : Component) (pad neg : Bool)
    (u v : Vertex) (t : Nat) (z : Int) : Prop :=
  ∃ es w, Walk I (Legal I c pad) u es v t w ∧ z=sign neg w

theorem reach_nil (I : Instance) (c : Component) (pad neg : Bool) (u : Vertex) :
    Reach I c pad neg u u 0 0 := ⟨[],0,.nil _,(sign_zero neg).symm⟩

theorem reach_edge (I : Instance) (c : Component) (pad neg : Bool) (e : Code)
    (legal : Legal I c pad e) :
    Reach I c pad neg (source I e) (target I e) (resource e) (sign neg (weight I e)) :=
  ⟨[e],weight I e,by simpa using Walk.cons legal (Walk.nil (target I e)),rfl⟩

theorem reach_append (I : Instance) (c : Component) (pad neg : Bool)
    {u k v : Vertex} {s t : Nat} {x y : Int}
    (left : Reach I c pad neg u k s x) (right : Reach I c pad neg k v t y) :
    Reach I c pad neg u v (s+t) (x+y) := by
  obtain ⟨es,w,hw,rfl⟩ := left
  obtain ⟨fs,r,hr,rfl⟩ := right
  exact ⟨es++fs,w+r,walk_append I (Legal I c pad) hw hr,(sign_add neg w r).symm⟩

theorem reach_target_valid (I : Instance) (c : Component) (pad neg : Bool)
    {u v : Vertex} {t : Nat} {z : Int}
    (reach : Reach I c pad neg u v t z) (valid : vertexValid I u) : vertexValid I v := by
  obtain ⟨es,w,walk,eq⟩ := reach
  clear eq z
  induction walk with
  | nil => exact valid
  | cons edge tail ih => exact ih (legal_target I c pad _ edge)

def FirstSplit (I : Instance) (c : Component) (pad neg : Bool)
    (u v : Vertex) (t : Nat) (z : Int) : Prop :=
  ∃ k e x y,
    Reach I c pad neg u k 0 x ∧ Legal I c pad e ∧ source I e=k ∧ resource e=1 ∧
    Reach I c pad neg (target I e) v t y ∧ z=x+sign neg (weight I e)+y

theorem walk_first_split (I : Instance) (c : Component) (pad neg : Bool)
    {u v : Vertex} {es : List Code} {count : Nat} {w : Int}
    (walk : Walk I (Legal I c pad) u es v count w) (t : Nat) (eq : count=t+1) :
    FirstSplit I c pad neg u v t (sign neg w) := by
  induction walk generalizing t with
  | nil => omega
  | @cons e es v count w edge tail ih =>
    rcases resource_binary e with hz | ho
    · have rest : count=t+1 := by omega
      obtain ⟨k,f,x,y,pre,hf,src,one,post,total⟩ := ih t rest
      have step := reach_edge I c pad neg e edge
      rw [hz] at step
      have both := reach_append I c pad neg step pre
      refine ⟨k,f,sign neg (weight I e)+x,y,by simpa using both,hf,src,one,post,?_⟩
      rw [sign_add]
      omega
    · have rest : count=t := by omega
      subst count
      exact ⟨source I e,e,0,sign neg w,reach_nil I c pad neg _,edge,rfl,ho,
        ⟨es,w,tail,rfl⟩,by rw [sign_add]; omega⟩

theorem reach_first_split (I : Instance) (c : Component) (pad neg : Bool)
    {u v : Vertex} {t : Nat} {z : Int} (reach : Reach I c pad neg u v (t+1) z) :
    FirstSplit I c pad neg u v t z := by
  obtain ⟨es,w,walk,rfl⟩ := reach
  exact walk_first_split I c pad neg walk t rfl

theorem reach_positive_split (I : Instance) (c : Component) (pad neg : Bool)
    {u v : Vertex} {t : Nat} {z : Int} (reach : Reach I c pad neg u v (t+1) z) :
    ∃ k x y, Reach I c pad neg u k 1 x ∧ Reach I c pad neg k v t y ∧ z=x+y := by
  obtain ⟨k,e,x,y,pre,legal,src,one,post,total⟩ := reach_first_split I c pad neg reach
  have edge := reach_edge I c pad neg e legal
  rw [src,one] at edge
  exact ⟨target I e,x+sign neg (weight I e),y,
    by simpa using reach_append I c pad neg pre edge,post,total⟩

end Bridge
end Ohlc
