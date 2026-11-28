import Ohlc.ScatterIndex

set_option autoImplicit false
namespace Ohlc
namespace Scatter
open Weighted Tropical

def setCell {n : Nat} (D : Dense n) (i j : Fin n) (w : Weight) : Dense n :=
  D.set i.val ((D[i]).set j.val w j.isLt) i.isLt

theorem set_cell_entry {n : Nat} (D : Dense n) (i j a b : Fin n) (w : Weight) :
    entries (setCell D i j w) a b=if a=i ∧ b=j then w else entries D a b := by
  by_cases ha : a=i
  · subst a
    by_cases hb : b=j
    · subst b; simp [setCell,entries]
    · have hn : j.val≠b.val := by intro eq; exact hb (Fin.ext eq.symm)
      simp [setCell,entries,Vector.getElem_set_ne,hn,hb]
  · have hn : i.val≠a.val := by intro eq; exact ha (Fin.ext eq.symm)
    simp [setCell,entries,Vector.getElem_set_ne,hn,ha]

structure Matrices (n : Nat) where
  zero : Dense n
  one : Dense n

def empty (n : Nat) : Matrices n :=
  ⟨tabulate (fun _ _ => .infinity),tabulate (fun _ _ => .infinity)⟩

def atResource {n : Nat} (D : Matrices n) (r : Nat) : Dense n :=
  if r=0 then D.zero else if r=1 then D.one else tabulate (fun _ _ => .infinity)

/-- Each legal edge has one endpoint lookup pair and one selected matrix update. -/
def step (I : Instance) (c : Component) (pad neg : Bool) (vs : List Vertex)
    (agree : vs=Bridge.vertices I) (D : Matrices vs.length) (e : Code) : Matrices vs.length :=
  if legal : Bridge.Legal I c pad e then
    let a := lookup I vs agree (source I e) (Bridge.legal_source I c pad e legal)
    let b := lookup I vs agree (target I e) (Bridge.legal_target I c pad e legal)
    let w := .finite (Bridge.sign neg (weight I e))
    if resource e=0 then
      ⟨setCell D.zero a b (choose (entries D.zero a b) w),D.one⟩
    else ⟨D.zero,setCell D.one a b (choose (entries D.one a b) w)⟩
  else D

def loop (I : Instance) (c : Component) (pad neg : Bool) (vs : List Vertex)
    (agree : vs=Bridge.vertices I) : List Code → Matrices vs.length → Matrices vs.length
  | [],D => D
  | e::es,D => loop I c pad neg vs agree es (step I c pad neg vs agree D e)

def prepare (I : Instance) (c : Component) (pad neg : Bool) (vs : List Vertex)
    (agree : vs=Bridge.vertices I) : Matrices vs.length :=
  let es := paddedCandidates I c
  loop I c pad neg vs agree es (empty vs.length)

theorem update_entry {n : Nat} (D : Dense n) (a b i j : Fin n) (w : Weight) :
    entries (setCell D a b (choose (entries D a b) w)) i j=
      choose (entries D i j) (if i=a ∧ j=b then w else .infinity) := by
  rw [set_cell_entry]
  by_cases hit : i=a ∧ j=b
  · obtain ⟨rfl,rfl⟩ := hit
    simp
  · simp [hit,choose_infinity_right]

theorem step_canonical (I : Instance) (c : Component) (pad neg : Bool)
    (D : Matrices (Bridge.vertices I).length) (e : Code) (r : Nat) (i j : Bridge.Index I) :
    entries (atResource (step I c pad neg (Bridge.vertices I) rfl D e) r) i j=
      choose (entries (atResource D r) i j) (Bridge.edgeValue I c pad neg r i j e) := by
  by_cases legal : Bridge.Legal I c pad e
  · let a := Bridge.encode I (source I e) (Bridge.legal_source I c pad e legal)
    let b := Bridge.encode I (target I e) (Bridge.legal_target I c pad e legal)
    have src : source I e=Bridge.decode I i ↔ i=a := by
      constructor
      · intro h; apply Bridge.decode_injective I; exact h.symm.trans (Bridge.decode_encode I _ _).symm
      · intro h; subst i; exact (Bridge.decode_encode I _ _).symm
    have dst : target I e=Bridge.decode I j ↔ j=b := by
      constructor
      · intro h; apply Bridge.decode_injective I; exact h.symm.trans (Bridge.decode_encode I _ _).symm
      · intro h; subst j; exact (Bridge.decode_encode I _ _).symm
    rw [step,dif_pos legal]
    dsimp only
    rcases Bridge.resource_binary e with hz | ho
    · rw [if_pos hz]
      by_cases hr : r=0
      · subst r
        change entries (setCell D.zero a b (choose (entries D.zero a b) (.finite (Bridge.sign neg (weight I e))))) i j=
          choose (entries D.zero i j) (Bridge.edgeValue I c pad neg 0 i j e)
        rw [update_entry]
        simp only [Bridge.edgeValue,legal,true_and,src,dst,hz,and_true]
      · simp [atResource,hr,Bridge.edgeValue,legal,hz,Ne.symm hr,choose_infinity_right]
    · rw [if_neg (by omega : ¬resource e=0)]
      by_cases hr : r=0
      · subst r
        simp [atResource,Bridge.edgeValue,legal,ho,choose_infinity_right]
      · by_cases h1 : r=1
        · subst r
          change entries (setCell D.one a b (choose (entries D.one a b) (.finite (Bridge.sign neg (weight I e))))) i j=
            choose (entries D.one i j) (Bridge.edgeValue I c pad neg 1 i j e)
          rw [update_entry]
          simp only [Bridge.edgeValue,legal,true_and,src,dst,ho,and_true]
        · simp [atResource,hr,h1,Bridge.edgeValue,legal,ho,Ne.symm h1,choose_infinity_right]
  · rw [step,dif_neg legal]
    simp [Bridge.edgeValue,legal,choose_infinity_right]

theorem loop_canonical (I : Instance) (c : Component) (pad neg : Bool)
    (es : List Code) (D : Matrices (Bridge.vertices I).length) (r : Nat) (i j : Bridge.Index I) :
    entries (atResource (loop I c pad neg (Bridge.vertices I) rfl es D) r) i j=
      choose (entries (atResource D r) i j) (aggregate es (Bridge.edgeValue I c pad neg r i j)) := by
  induction es generalizing D with
  | nil => exact (choose_infinity_right _).symm
  | cons e es ih =>
    simp only [loop,ih,step_canonical,aggregate,choose_assoc]

theorem prepare_canonical (I : Instance) (c : Component) (pad neg : Bool) (r : Nat) :
    entries (atResource (prepare I c pad neg (Bridge.vertices I) rfl) r)=Bridge.adjacency I c pad neg r := by
  funext i j
  rw [prepare,loop_canonical]
  have init : entries (atResource (empty (Bridge.vertices I).length) r) i j=.infinity := by
    simp only [atResource,empty]
    split <;> simp [entries_tabulate]
  rw [init,choose_infinity_left]
  rfl

theorem prepare_agrees (I : Instance) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (r : Nat) :
    HEq (atResource (prepare I c pad neg vs agree) r) (tabulate (Bridge.adjacency I c pad neg r)) := by
  subst vs
  apply heq_of_eq
  rw [← tabulate_entries (atResource (prepare I c pad neg (Bridge.vertices I) rfl) r),prepare_canonical]

end Scatter
end Ohlc
