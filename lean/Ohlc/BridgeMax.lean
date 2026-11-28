import Ohlc.BridgeResult

set_option autoImplicit false
namespace Ohlc
namespace Bridge
open Weighted Tropical

theorem edge_negated (I : Instance) (c : Component) (pad : Bool) (t : Nat) (i j : Index I) (z : Int) :
    EdgeRel I c pad true t i j z ↔ EdgeRel I c pad false t i j (-z) := by
  constructor
  · rintro ⟨e,legal,src,dst,res,eq⟩
    refine ⟨e,legal,src,dst,res,?_⟩
    dsimp [sign] at eq ⊢; omega
  · rintro ⟨e,legal,src,dst,res,eq⟩
    refine ⟨e,legal,src,dst,res,?_⟩
    dsimp [sign] at eq ⊢; omega

theorem maximum_adjacency_represents (I : Instance) (c : Component) (pad : Bool) (t : Nat)
    (i j : Index I) :
    RepresentsMaximum (maxAdjacency I c pad t i j) (EdgeRel I c pad false t i j) :=
  represents_negated _ _ (represents_congr _ _ _ (edge_negated I c pad t i j)
    (adjacency_represents I c pad true t i j))

theorem maximum_zero_represents (I : Instance) (c : Component) (pad : Bool) (i j : Index I) :
    RepresentsMaximum (maxZero I c pad i j) (Support I c pad i j 0) :=
  represents_negated _ _ (represents_congr _ _ _ (reach_negated I c pad 0 i j)
    (zero_represents I c pad true i j))

theorem maximum_zero_closure (I : Instance) (c : Component) (pad : Bool) :
    maxZero I c pad=maxBoundedClosure (maxAdjacency I c pad 0) (2*N I+1) := by
  simp only [maxZero,maxBoundedClosure,maxAdjacency,negate_matrix_involution,zero]

theorem maximum_zero_idempotent (I : Instance) (c : Component) (pad : Bool) :
    maxProduct (maxZero I c pad) (maxZero I c pad)=maxZero I c pad := by
  simp only [maxProduct,maxZero,negate_matrix_involution,zero_idempotent]

def maxBlock (I : Instance) (c : Component) (pad : Bool) : Matrix (vertices I).length :=
  maxProduct (maxProduct (maxZero I c pad) (maxAdjacency I c pad 1)) (maxZero I c pad)

theorem max_block_dual (I : Instance) (c : Component) (pad : Bool) :
    maxBlock I c pad=negateMatrix (block I c pad true) := by
  simp only [maxBlock,maxProduct,maxZero,maxAdjacency,negate_matrix_involution,block,unit]

theorem maximum_block_represents (I : Instance) (c : Component) (pad : Bool) (i j : Index I) :
    RepresentsMaximum (maxBlock I c pad i j) (Support I c pad i j 1) := by
  rw [max_block_dual]
  exact represents_negated _ _ (represents_congr _ _ _ (reach_negated I c pad 1 i j)
    (block_represents I c pad true i j))

theorem adjacency_absent (I : Instance) (c : Component) (pad : Bool) (t : Nat) (i j : Index I) :
    adjacency I c pad false t i j=.infinity ↔ ¬ ∃ w, EdgeRel I c pad false t i j w :=
  represents_infinity _ _ (adjacency_represents I c pad false t i j)

theorem maximum_adjacency_absent (I : Instance) (c : Component) (pad : Bool) (t : Nat) (i j : Index I) :
    maxAdjacency I c pad t i j=.infinity ↔ ¬ ∃ w, EdgeRel I c pad false t i j w :=
  maximum_infinity _ _ (maximum_adjacency_represents I c pad t i j)

end Bridge
end Ohlc
