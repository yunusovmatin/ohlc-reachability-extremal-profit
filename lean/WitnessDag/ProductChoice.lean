import WitnessDag.Roots
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.Witness
open Tropical Weighted Efficient

structure ProductPick (n : Nat) where
 middle : Fin n
 left : Root n
 right : Root n
 gain : Int
 deriving DecidableEq

def productTerm {n : Nat} (left right : Roots n) (i j q : Fin n) : Weight:=
 times (rootWeight left.cells[i][q]) (rootWeight right.cells[q][j])
def productChoice {n : Nat} (left right : Roots n) (i j : Fin n) : Option ((Fin n)×Int):=
 select (productTerm left right i j) (List.finRange n)

def productPick {n : Nat} (left right : Roots n) (i j : Fin n) : Option (ProductPick n):=
 match productChoice left right i j with
 | none=>none
 | some (q,w)=>match left.cells[i][q],right.cells[q][j] with
   | some a,some b=>some ⟨q,a,b,w⟩
   | _,_=>none

def productPickWeight {n : Nat} : Option (ProductPick n)→Weight
 | none=>.infinity
 | some p=>.finite p.gain

theorem product_pick_facts {n : Nat} (left right : Roots n) (i j : Fin n) (p : ProductPick n)
 (picked : productPick left right i j=some p) :
 left.cells[i][p.middle]=some p.left ∧ right.cells[p.middle][j]=some p.right ∧ p.gain=p.left.gain+p.right.gain := by
 cases selected : productChoice left right i j with
 | none=>simp [productPick,selected] at picked
 | some pair=>
  rcases pair with ⟨q,w⟩
  cases ha : left.cells[i.val][q.val] with
  | none=>simp [productPick,selected,ha] at picked
  | some a=>
   cases hb : right.cells[q.val][j.val] with
   | none=>simp [productPick,selected,hb] at picked
   | some b=>
    have eq : p=⟨q,a,b,w⟩:=by simpa only [productPick,selected,Fin.getElem_fin,ha,hb,Option.some.injEq] using picked.symm
    subst p
    have value:=(select_member (productTerm left right i j) (List.finRange n) q w selected).2
    change times (rootWeight left.cells[i][q]) (rootWeight right.cells[q][j])=.finite w at value
    simp only [Fin.getElem_fin,ha,hb,rootWeight,times,Weight.finite.injEq] at value
    exact ⟨ha,hb,value.symm⟩

theorem product_choice_numeric {n : Nat} (left right : Roots n) (i j : Fin n) :
 pickWeight (productChoice left right i j)=entries (denseProduct left.matrix right.matrix) i j := by
 rw [productChoice,select_weight,entries_product]
 simp only [product,Roots.matrix,entries_tabulate]
 rfl

theorem product_pick_numeric {n : Nat} (left right : Roots n) (i j : Fin n) :
 productPickWeight (productPick left right i j)=entries (denseProduct left.matrix right.matrix) i j := by
 have numeric:=product_choice_numeric left right i j
 cases selected : productChoice left right i j with
 | none=>simpa only [productPick,selected,pickWeight,productPickWeight] using numeric
 | some pair=>
  rcases pair with ⟨q,w⟩
  have value:=(select_member (productTerm left right i j) (List.finRange n) q w selected).2
  change times (rootWeight left.cells[i][q]) (rootWeight right.cells[q][j])=.finite w at value
  cases ha : left.cells[i.val][q.val] with
  | none=>simp [ha,rootWeight,times] at value
  | some a=>
   cases hb : right.cells[q.val][j.val] with
   | none=>simp [hb,rootWeight,times] at value
   | some b=>
    simpa only [productPick,selected,Fin.getElem_fin,ha,hb,pickWeight,productPickWeight] using numeric
end Ohlc.Witness
