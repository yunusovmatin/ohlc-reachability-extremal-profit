import WitnessDag.Selection
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace Ohlc.Witness
open Tropical Efficient

theorem aggregate_map {α β : Type} (f : β→Weight) (g : α→β) (xs : List α) :
 aggregate (xs.map g) f=aggregate xs (fun x=>f (g x)) := by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>simp only [List.map_cons,aggregate,ih]

def zeroLabels (n : Nat) : List (Option (Fin n)):=none::(List.finRange n).map some

def zeroTerm {n : Nat} (A Z : Dense n) (i j : Fin n) : Option (Fin n)→Weight
 | none=>identity n i j
 | some q=>times (entries Z i q) (entries A q j)

def zeroChoice {n : Nat} (A Z : Dense n) (i j : Fin n) : Option ((Option (Fin n))×Int):=
 select (zeroTerm A Z i j) (zeroLabels n)

theorem zero_choice_column {n : Nat} (A Z : Dense n) (i j : Fin n) :
 pickWeight (zeroChoice A Z i j)=columnValue A Z j i := by
 rw [zeroChoice,select_weight]
 simp only [zeroLabels,aggregate,zeroTerm,aggregate_map,columnValue]

theorem final_bellman {n : Nat} (A : Dense n) (rank : Fin n→Nat) (ranked : Ranked (entries A) rank) (i j : Fin n) :
 entries (closure A rank) i j=columnValue A (closure A rank) j i := by
 exact represents_unique _ _ _ (closure_represents A rank ranked i j)
  (column_represents A (closure A rank) rank ranked j i (fun q _=>closure_represents A rank ranked i q))

theorem zero_choice_value {n : Nat} (A : Dense n) (rank : Fin n→Nat) (ranked : Ranked (entries A) rank) (i j : Fin n) :
 pickWeight (zeroChoice A (closure A rank) i j)=entries (closure A rank) i j := by
 rw [zero_choice_column,←final_bellman A rank ranked]

theorem zero_choice_finite {n : Nat} (A : Dense n) (rank : Fin n→Nat) (ranked : Ranked (entries A) rank) (i j : Fin n) (w : Int) :
 entries (closure A rank) i j=.finite w ↔ ∃k,zeroChoice A (closure A rank) i j=some (k,w) := by
 rw [←zero_choice_value A rank ranked]
 cases h : zeroChoice A (closure A rank) i j with
 | none=>simp [pickWeight]
 | some p=>
  rcases p with ⟨k,z⟩
  simp only [pickWeight,Weight.finite.injEq,Option.some.injEq,Prod.mk.injEq]
  constructor
  · intro eq;subst z;exact ⟨k,rfl,rfl⟩
  · rintro ⟨_,_,eq⟩;exact eq

theorem zero_choice_absent {n : Nat} (A : Dense n) (rank : Fin n→Nat) (ranked : Ranked (entries A) rank) (i j : Fin n) :
 zeroChoice A (closure A rank) i j=none ↔ entries (closure A rank) i j=.infinity := by
 rw [←zero_choice_value A rank ranked]
 cases zeroChoice A (closure A rank) i j <;> simp [pickWeight]

theorem zero_choice_empty {n : Nat} (A Z : Dense n) (i j : Fin n) (w : Int)
 (selected : zeroChoice A Z i j=some (none,w)) : i=j ∧ w=0 := by
 have val:=(select_member (zeroTerm A Z i j) (zeroLabels n) none w selected).2
 change identity n i j=.finite w at val
 unfold identity at val
 split at val
 · exact ⟨by assumption,by cases val; rfl⟩
 · contradiction

theorem zero_choice_pred {n : Nat} (A Z : Dense n) (rank : Fin n→Nat) (ranked : Ranked (entries A) rank)
 (i j q : Fin n) (w : Int) (selected : zeroChoice A Z i j=some (some q,w)) :
 ∃x y,entries Z i q=.finite x ∧ entries A q j=.finite y ∧ w=x+y ∧ rank q<rank j := by
 have val:=(select_member (zeroTerm A Z i j) (zeroLabels n) (some q) w selected).2
 change times (entries Z i q) (entries A q j)=.finite w at val
 cases hx : entries Z i q with
 | infinity=>simp [hx,times] at val
 | finite x=>
  cases hy : entries A q j with
  | infinity=>simp [hx,hy,times] at val
  | finite y=>
   have eq : x+y=w:=by simpa only [hx,hy,times,Weight.finite.injEq] using val
   exact ⟨x,y,rfl,rfl,eq.symm,ranked q j y hy⟩

/-- Reconstruction follows stored predecessor choices by strict destination rank;
 it does not choose an already-attaining matrix walk. -/
theorem zero_choice_reconstruction {n : Nat} (A : Dense n) (rank : Fin n→Nat)
 (ranked : Ranked (entries A) rank) (i j : Fin n) (k : Option (Fin n)) (w : Int)
 (selected : zeroChoice A (closure A rank) i j=some (k,w)) :
 ∃t,MatrixWalk (entries A) i t j w := by
 generalize hj : rank j=r
 induction r using Nat.strongRecOn generalizing j k w with
 | ind r ih=>
  cases k with
  | none=>
   obtain ⟨rfl,rfl⟩:=zero_choice_empty A (closure A rank) i j w selected
   exact ⟨0,MatrixWalk.nil i⟩
  | some q=>
   obtain ⟨x,y,pre,edge,total,less⟩:=zero_choice_pred A (closure A rank) rank ranked i j q w selected
   obtain ⟨label,picked⟩:=(zero_choice_finite A rank ranked i q x).mp pre
   obtain ⟨t,path⟩:=ih (rank q) (by omega) q label x picked rfl
   subst w
   exact ⟨t+1,MatrixWalk.snoc path edge⟩
end Ohlc.Witness
