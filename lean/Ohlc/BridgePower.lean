import Ohlc.BridgeZero

set_option autoImplicit false
namespace Ohlc
namespace Bridge
open Weighted Tropical

def unit (I : Instance) (c : Component) (pad neg : Bool) : Matrix (vertices I).length :=
  adjacency I c pad neg 1

def block (I : Instance) (c : Component) (pad neg : Bool) : Matrix (vertices I).length :=
  product (product (zero I c pad neg) (unit I c pad neg)) (zero I c pad neg)

theorem block_represents (I : Instance) (c : Component) (pad neg : Bool) (i j : Index I) :
    Represents (block I c pad neg i j)
      (Reach I c pad neg (decode I i) (decode I j) 1) := by
  let P := fun i j z => Reach I c pad neg (decode I i) (decode I j) 0 z
  let Q := EdgeRel I c pad neg 1
  let R := fun i j z => ∃ k x y, P i k x ∧ Q k j y ∧ z=x+y
  have first : ∀ i j, Represents (product (zero I c pad neg) (unit I c pad neg) i j) (R i j) :=
    product_represents _ _ P Q (zero_represents I c pad neg) (adjacency_represents I c pad neg 1)
  have h := product_represents _ _ R P first (zero_represents I c pad neg) i j
  apply represents_congr _ _ _ _ h
  intro z
  constructor
  · rintro ⟨l,a,b,⟨k,x,y,pre,edge,rfl⟩,post,rfl⟩
    have one := reach_append I c pad neg pre (edge_relation_reach I c pad neg 1 edge)
    simpa using reach_append I c pad neg one post
  · intro reach
    obtain ⟨v,e,x,y,pre,legal,src,one,post,total⟩ := reach_first_split I c pad neg reach
    let k := encode I (source I e) (legal_source I c pad e legal)
    let l := encode I (target I e) (legal_target I c pad e legal)
    have hk : decode I k=source I e := decode_encode I _ _
    have hl : decode I l=target I e := decode_encode I _ _
    refine ⟨l,x+sign neg (weight I e),y,⟨k,x,sign neg (weight I e),?_,?_,rfl⟩,?_,total⟩
    · change Reach I c pad neg (decode I i) (decode I k) 0 x
      simpa only [hk,src] using pre
    · exact ⟨e,legal,hk.symm,hl.symm,one,rfl⟩
    · change Reach I c pad neg (decode I l) (decode I j) 0 y
      simpa only [hl] using post

theorem positive_power_represents (I : Instance) (c : Component) (pad neg : Bool)
    (t : Nat) (positive : 0<t) (i j : Index I) :
    Represents (power (block I c pad neg) t i j)
      (Reach I c pad neg (decode I i) (decode I j) t) := by
  induction t generalizing i j with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      simpa only [power,product_identity_left] using block_represents I c pad neg i j
    | succ t =>
      rw [power_front]
      have h := product_represents (block I c pad neg) (power (block I c pad neg) (t+1))
        (fun i k z => Reach I c pad neg (decode I i) (decode I k) 1 z)
        (fun k j z => Reach I c pad neg (decode I k) (decode I j) (t+1) z)
        (block_represents I c pad neg) (ih (by omega)) i j
      apply represents_congr _ _ _ _ h
      intro z
      constructor
      · rintro ⟨k,x,y,left,right,rfl⟩
        have both := reach_append I c pad neg left right
        simpa only [Nat.add_comm 1 (t+1)] using both
      · intro reach
        obtain ⟨v,x,y,left,right,total⟩ := reach_positive_split I c pad neg reach
        have valid := reach_target_valid I c pad neg left (decode_valid I i)
        let k := encode I v valid
        have hk : decode I k=v := decode_encode I _ _
        exact ⟨k,x,y,by simpa only [hk] using left,by simpa only [hk] using right,total⟩

def optimum (I : Instance) (c : Component) (pad neg : Bool) (t : Nat) : Matrix (vertices I).length :=
  if t=0 then zero I c pad neg else power (block I c pad neg) t

theorem optimum_represents (I : Instance) (c : Component) (pad neg : Bool) (t : Nat) (i j : Index I) :
    Represents (optimum I c pad neg t i j)
      (Reach I c pad neg (decode I i) (decode I j) t) := by
  by_cases hz : t=0
  · subst t; exact zero_represents I c pad neg i j
  · rw [optimum,if_neg hz]
    exact positive_power_represents I c pad neg t (by omega) i j

end Bridge
end Ohlc
