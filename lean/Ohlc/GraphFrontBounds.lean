import Ohlc.GraphPreparationPrefix

set_option autoImplicit false
namespace Ohlc
namespace GraphBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit

theorem quadratic_scan_scale (I : Instance) (b : Nat) (fit : InputFits I b) (n c : Nat)
    (hn : n≤32*(N I+1)^2) :
    (c*(n+1))*(wordBudget I b)^2≤(c*13200)*(N I+1)^2*(combinedWidth I b)^2 := by
  have one : 1≤(N I+1)^2 := Nat.one_le_pow _ _ (by omega)
  have size : n+1≤33*(N I+1)^2 := by omega
  have times := Nat.mul_le_mul (Nat.mul_le_mul_left c size) (scale_width_square I b fit)
  have normal : (c*(33*(N I+1)^2))*(400*(combinedWidth I b)^2)=
      (c*13200)*(N I+1)^2*(combinedWidth I b)^2 := by
    calc
      _=(c*(33*400))*(N I+1)^2*(combinedWidth I b)^2 := by ac_rfl
      _=_ := rfl
  rw [normal] at times
  exact times

theorem indexed_lookup_polynomial (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (x : Vertex) (mem : x∈(indexedVertices I b C).value) :
    (lookupBits I b (indexedVertices I b C).value x mem).bitOperations≤
      290400000*(N I+1)^2*(combinedWidth I b)^2 := by
  have bound := lookup_bits_bound I b _ x mem (indexed_vertices_length I b C)
    (indexed_vertex_bound I b fit C x mem) (indexed_vertex_bound I b fit C)
  exact Nat.le_trans bound (quadratic_scan_scale I b fit _ 22000 (indexed_vertices_length I b C))

theorem indexed_rank_list_polynomial (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) :
    (rankListBits I b C (indexedVertices I b C).value).bitOperations≤
      26400000*(N I+1)^2*(combinedWidth I b)^2 := by
  have bound := rank_list_bound I b C _ (indexed_vertex_bound I b fit C)
  exact Nat.le_trans bound (quadratic_scan_scale I b fit _ 2000 (indexed_vertices_length I b C))

theorem index_front_polynomial (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (c : Component) :
    (indexFront I b C c).bitOperations≤21000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  have part := index_front_counter I b fit C c
  have vertices := indexed_vertices_polynomial I b fit C
  have scans := quadratic_scan_scale I b fit _ 50000 (indexed_vertices_length I b C)
  have upper := Nat.mul_le_mul_right ((combinedWidth I b)^2)
    (raise_degree (show 0<N I+1 by omega) 660000000 2 4 (by decide))
  simp only [Nat.reduceMul,Nat.mul_assoc] at vertices scans upper part ⊢
  omega

/-- Partial root only. No prefixCharge bound is asserted for the complete query. -/
theorem partial_preparation_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    (cachedQueryPrefix I b c pad neg).value=(queryPreparation I (buildCache I).value c pad neg).value ∧
    (indexFront I b (buildCache I).value c).bitOperations≤
      21000000000*(N I+1)^4*(combinedWidth I b)^2 ∧
    (rankListBits I b (buildCache I).value (indexedVertices I b (buildCache I).value).value).bitOperations≤
      26400000*(N I+1)^2*(combinedWidth I b)^2 :=
  ⟨cached_query_prefix_value I b c pad neg,index_front_polynomial I b fit _ c,
    indexed_rank_list_polynomial I b fit _⟩

end GraphBit
end Ohlc
