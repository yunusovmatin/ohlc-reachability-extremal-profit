import TenStore
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace Ohlc.Witness
open Tropical

def pickWeight {α : Type} : Option (α×Int) → Weight
 | none=>.infinity
 | some (_,w)=>.finite w

def liftPick {α : Type} (x : α) : Weight → Option (α×Int)
 | .infinity=>none
 | .finite w=>some (x,w)

def choosePick {α : Type} : Option (α×Int) → Option (α×Int) → Option (α×Int)
 | none,b=>b
 | a,none=>a
 | some (a,x),some (b,y)=>if x≤y then some (a,x) else some (b,y)

def select {α : Type} (f : α→Weight) : List α → Option (α×Int)
 | []=>none
 | x::xs=>choosePick (liftPick x (f x)) (select f xs)

theorem lift_weight {α : Type} (x : α) (w : Weight) : pickWeight (liftPick x w)=w := by cases w <;> rfl

theorem choose_pick_weight {α : Type} (a b : Option (α×Int)) :
 pickWeight (choosePick a b)=choose (pickWeight a) (pickWeight b) := by
 cases a with
 | none=>rw [choosePick,pickWeight,choose_infinity_left]
 | some a=>
  cases b with
  | none=>rfl
  | some b=>
   rcases a with ⟨a,x⟩;rcases b with ⟨b,y⟩
   dsimp only [choosePick,pickWeight,choose]
   by_cases h : x≤y
   · rw [if_pos h,Int.min_eq_left h]
   · rw [if_neg h,Int.min_eq_right (by omega : y≤x)]

theorem choose_pick_origin {α : Type} (a b : Option (α×Int)) : choosePick a b=a ∨ choosePick a b=b := by
 cases a with
 | none=>rw [choosePick];exact Or.inr rfl
 | some a=>
  cases b with
  | none=>exact Or.inl rfl
  | some b=>
   rcases a with ⟨a,x⟩;rcases b with ⟨b,y⟩
   dsimp only [choosePick];split
   · exact Or.inl rfl
   · exact Or.inr rfl

theorem select_weight {α : Type} (f : α→Weight) (xs : List α) : pickWeight (select f xs)=aggregate xs f := by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>rw [select,choose_pick_weight,lift_weight,ih,aggregate]

theorem select_member {α : Type} (f : α→Weight) (xs : List α) (x : α) (w : Int)
 (selected : select f xs=some (x,w)) : x∈xs ∧ f x=.finite w := by
 induction xs with
 | nil=>simp [select] at selected
 | cons y ys ih=>
  have origin:=choose_pick_origin (liftPick y (f y)) (select f ys)
  change choosePick (liftPick y (f y)) (select f ys)=some (x,w) at selected
  rcases origin with left | right
  · rw [left] at selected
    cases value : f y with
    | infinity=>simp [liftPick,value] at selected
    | finite z=>
     simp only [value,liftPick,Option.some.injEq,Prod.mk.injEq] at selected
     rcases selected with ⟨rfl,rfl⟩
     exact ⟨List.mem_cons_self,value⟩
  · rw [right] at selected
    have h:=ih selected
    exact ⟨List.mem_cons_of_mem y h.1,h.2⟩

theorem select_finite {α : Type} (f : α→Weight) (xs : List α) (w : Int) :
 aggregate xs f=.finite w ↔ ∃x,select f xs=some (x,w) := by
 rw [←select_weight]
 cases h : select f xs with
 | none=>simp [pickWeight]
 | some a=>
  rcases a with ⟨x,z⟩
  simp only [pickWeight,Weight.finite.injEq,Option.some.injEq,Prod.mk.injEq]
  constructor
  · intro eq;subst z;exact ⟨x,rfl,rfl⟩
  · rintro ⟨_,_,eq⟩;exact eq

theorem select_infinity {α : Type} (f : α→Weight) (xs : List α) :
 aggregate xs f=.infinity ↔ select f xs=none := by
 rw [←select_weight]
 cases select f xs <;> simp [pickWeight]

theorem tie_left {α : Type} (a b : α) (x y : Int) (le : x≤y) :
 choosePick (some (a,x)) (some (b,y))=some (a,x) := by rw [choosePick,if_pos le]
end Ohlc.Witness
