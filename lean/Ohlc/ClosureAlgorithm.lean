import Ohlc.ClosureOrder

set_option autoImplicit false
namespace Ohlc
namespace Efficient
open Tropical

def Path {n : Nat} (A : Matrix n) (i j : Fin n) (z : Int) : Prop :=
  ∃ t, MatrixWalk A i t j z

def columnValue {n : Nat} (A D : Dense n) (k i : Fin n) : Weight :=
  choose (identity n i k)
    (aggregate (List.finRange n) (fun q => times (entries D i q) (entries A q k)))

def fillColumn {n : Nat} (A D : Dense n) (k : Fin n) : Dense n :=
  tabulate (fun i j => if j=k then columnValue A D k i else entries D i j)

def process {n : Nat} (A : Dense n) : List (Fin n) → Dense n → Dense n
  | [],D => D
  | k::ks,D => process A ks (fillColumn A D k)

def closure {n : Nat} (A : Dense n) (rank : Fin n → Nat) : Dense n :=
  process A (sortRank rank (List.finRange n)) (tabulate (fun _ _ => .infinity))

theorem empty_represents {n : Nat} (i j : Fin n) :
    Represents (identity n i j) (fun z => i=j ∧ z=0) := by
  by_cases eq : i=j
  · subst j; rw [identity,if_pos rfl]; exact ⟨⟨rfl,rfl⟩,fun z hz => by omega⟩
  · rw [identity,if_neg eq]; exact fun z hz => eq hz.1

theorem column_represents {n : Nat} (A D : Dense n) (rank : Fin n → Nat)
    (ranked : Ranked (entries A) rank) (k i : Fin n)
    (complete : ∀ q, rank q<rank k → Represents (entries D i q) (Path (entries A) i q)) :
    Represents (columnValue A D k i) (Path (entries A) i k) := by
  let P := fun q z => ∃ x y, Path (entries A) i q x ∧ entries A q k=.finite y ∧ z=x+y
  have each : ∀ q∈List.finRange n,
      Represents (times (entries D i q) (entries A q k)) (P q) := by
    intro q _
    cases value : entries A q k with
    | infinity =>
      rw [times_infinity_right]
      intro z hz
      obtain ⟨x,y,_,bad,_⟩ := hz
      rw [value] at bad
      contradiction
    | finite w =>
      exact represents_times _ _ _ _ (complete q (ranked q k w value))
        (by simpa only [value] using weight_represents (entries A q k))
  have incoming := aggregate_represents (List.finRange n) _ P each
  have combined := represents_choose _ _ _ _ (empty_represents i k) incoming
  apply represents_congr _ _ _ _ combined
  intro z
  constructor
  · intro hz
    rcases hz with ⟨rfl,rfl⟩ | hz
    · exact ⟨0,.nil i⟩
    · rw [family_support_iff] at hz
      obtain ⟨q,_,⟨x,y,⟨t,before⟩,edge,rfl⟩⟩ := hz
      exact ⟨t+1,.snoc before edge⟩
  · rintro ⟨t,walk⟩
    cases walk with
    | nil => exact Or.inl ⟨rfl,rfl⟩
    | @snoc q k t x y before edge =>
      exact Or.inr ((family_support_iff _ _ _).mpr ⟨q,fin_range_complete q,x,y,⟨t,before⟩,edge,rfl⟩)

theorem process_represents {n : Nat} (A : Dense n) (rank : Fin n → Nat)
    (ranked : Ranked (entries A) rank) (xs : List (Fin n))
    (sorted : xs.Pairwise (fun a b => rank a≤rank b)) (D : Dense n)
    (complete : ∀ i j, j∉xs → Represents (entries D i j) (Path (entries A) i j)) :
    ∀ i j, Represents (entries (process A xs D) i j) (Path (entries A) i j) := by
  induction xs generalizing D with
  | nil => exact fun i j => complete i j (by simp)
  | cons k ks ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    have col : ∀ i, Represents (columnValue A D k i) (Path (entries A) i k) := by
      intro i
      apply column_represents A D rank ranked k i
      intro q less
      apply complete i q
      intro mem
      rcases List.mem_cons.mp mem with rfl | mem
      · omega
      · have h := head q mem; omega
    apply ih tail (fillColumn A D k)
    intro i j absent
    simp only [fillColumn,entries_tabulate]
    by_cases eq : j=k
    · subst j; rw [if_pos rfl]; exact col i
    · rw [if_neg eq]
      exact complete i j (by simpa only [List.mem_cons,not_or] using And.intro eq absent)

theorem closure_represents {n : Nat} (A : Dense n) (rank : Fin n → Nat)
    (ranked : Ranked (entries A) rank) (i j : Fin n) :
    Represents (entries (closure A rank) i j) (Path (entries A) i j) := by
  apply process_represents A rank ranked _ (sort_sorted rank _) _
  intro i j absent
  exact False.elim (absent ((sort_mem rank j _).mpr (fin_range_complete j)))

theorem closure_agrees {n : Nat} (A : Dense n) (rank : Fin n → Nat) (M : Nat)
    (ranked : Ranked (entries A) rank) (bounded : ∀ i, rank i≤M) :
    entries (closure A rank)=boundedClosure (entries A) M := by
  funext i j
  exact represents_unique _ _ _ (closure_represents A rank ranked i j)
    (Tropical.closure_represents _ _ _ ranked bounded i j)

def zero (I : Instance) (c : Weighted.Component) (pad neg : Bool) : Dense (Bridge.vertices I).length :=
  closure (tabulate (Bridge.adjacency I c pad neg 0)) (fun i => Weighted.rank I (Bridge.decode I i))

theorem zero_agrees (I : Instance) (c : Weighted.Component) (pad neg : Bool) :
    entries (zero I c pad neg)=Bridge.zero I c pad neg := by
  have h := closure_agrees (tabulate (Bridge.adjacency I c pad neg 0))
    (fun i => Weighted.rank I (Bridge.decode I i)) (2*Weighted.N I+1)
    (by rw [entries_tabulate]; exact Bridge.zero_ranked I c pad neg) (Bridge.index_rank_bound I)
  simpa only [zero,Bridge.zero,entries_tabulate] using h

def maxZero (I : Instance) (c : Weighted.Component) (pad : Bool) : Dense (Bridge.vertices I).length :=
  denseNegate (zero I c pad true)

theorem max_zero_agrees (I : Instance) (c : Weighted.Component) (pad : Bool) :
    entries (maxZero I c pad)=Bridge.maxZero I c pad := by
  simp only [maxZero,entries_negate,zero_agrees,Bridge.maxZero]

end Efficient
end Ohlc
