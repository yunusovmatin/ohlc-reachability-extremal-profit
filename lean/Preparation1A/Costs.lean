import Preparation1A.Assembly

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Preparation1A
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem adjacent_word_width (I : Instance) (b : Nat) {n : Nat} (D : Dense n)
    (bounded : MatrixBound (3*2^b) D) : ∀i j,wordWidth (entries D i j)≤globalWidth I b := by
  intro i j
  cases eq : entries D i j with
  | infinity => exact global_width_positive I b
  | finite z =>
    have h:=bounded i j
    rw [eq] at h
    have w:=small_price_width z b h
    change 1+intWidth z≤globalWidth I b
    dsimp only [globalWidth,combinedWidth]
    omega

theorem scale_square (A n c S : Nat) (positive : 1≤A) (size : n≤32*A^2) :
    c*(n+1)^2*S≤(c*1089)*A^4*S := by
  have one:=Nat.one_le_pow 2 A positive
  have plus : n+1≤33*A^2:=by omega
  have square:=Nat.pow_le_pow_left plus 2
  rw [Nat.mul_pow,←Nat.pow_mul] at square
  have scaled:=Nat.mul_le_mul_right S (Nat.mul_le_mul_left c square)
  simpa only [Nat.mul_assoc] using scaled

theorem scale_linear (A n c S : Nat) (positive : 1≤A) (size : n≤32*A^2) :
    c*(n+1)*S≤(c*33)*A^2*S := by
  have one:=Nat.one_le_pow 2 A positive
  have plus : n+1≤33*A^2:=by omega
  exact Nat.mul_le_mul_right S (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left c plus)

theorem assembly_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (front : IndexedFront I c) :
    (assemble I b fit C c pad neg front).bitOperations≤50000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  let vs:=front.vertices
  let dim:=global_dimension I b vs.length (Loop.supplied_vertices_size I vs front.agrees)
  let loop:=Loop.execute I b fit C c pad neg vs front.agrees
  let labels:=ranks I b fit C vs front.agrees loop.1.heap (loop_rank_room I b fit C c pad neg vs front.agrees)
  let D:=(prepareWork I C c pad neg vs front.agrees).value
  have extent:=ranks_extension I b fit C vs front.agrees loop.1.heap (loop_rank_room I b fit C c pad neg vs front.agrees)
  have rep : PairRep labels.heap loop.1.refs dim D:=by
    have h:=pack_matrix_pair _ _ extent _ _ _ (Loop.execute_matrix_rep I b fit C c pad neg vs front.agrees)
    rw [scatter_preparation_value] at h
    exact h
  have bounds:=prepared_matrices_bounded I b fit C c pad neg vs front.agrees
  have zero:=read_matrix_bound I b labels.heap loop.1.refs.zero dim D.zero rep.zero (adjacent_word_width I b D.zero bounds.1)
  have one:=read_matrix_bound I b labels.heap loop.1.refs.one dim D.one rep.one (adjacent_word_width I b D.one bounds.2)
  have native:=read_ranks_bound I b labels.heap labels.value
    (rankListBits I b C vs).value.length (rank_space I b C vs front.agrees)
  have stored:=ranks_polynomial I b fit C vs front.agrees loop.1.heap (loop_rank_room I b fit C c pad neg vs front.agrees)
  have body : loop.2≤40000000000000*(N I+1)^5*(combinedWidth I b)^2:=
    Loop.execute_bit_bound I b fit C c pad neg vs front.agrees
  change labels.bitOperations≤500000000000*(N I+1)^4*(combinedWidth I b)^2 at stored
  have size:=Loop.supplied_vertices_size I vs front.agrees
  have sq:=scale_square (N I+1) vs.length 120000000 ((combinedWidth I b)^2) (by omega) size
  have lin:=scale_linear (N I+1) vs.length 30000000 ((combinedWidth I b)^2) (by omega) size
  have z5:=Nat.mul_le_mul_right ((combinedWidth I b)^2)
    (raise_degree (show 0<N I+1 by omega) (120000000*1089) 4 5 (by decide))
  have r5:=Nat.mul_le_mul_right ((combinedWidth I b)^2)
    (raise_degree (show 0<N I+1 by omega) (30000000*33) 2 5 (by decide))
  have s5:=Nat.mul_le_mul_right ((combinedWidth I b)^2)
    (raise_degree (show 0<N I+1 by omega) 500000000000 4 5 (by decide))
  have feeBound:=global_fee_linear I b
  have positive : 1≤(N I+1)^5:=Nat.one_le_pow _ _ (by omega)
  have scalar:=Nat.mul_le_mul_right (512000000*(combinedWidth I b)^2) positive
  change loop.2+labels.bitOperations+(readMatrix labels.heap loop.1.refs.zero dim).bitOperations+
    (readMatrix labels.heap loop.1.refs.one dim).bitOperations+
    (readRanks labels.heap labels.value (rankListBits I b C vs).value.length (rank_space I b C vs front.agrees)).bitOperations+
    32*fee (globalWidth I b)≤_
  have native' : (readRanks labels.heap labels.value (rankListBits I b C vs).value.length
      (rank_space I b C vs front.agrees)).bitOperations≤30000000*(vs.length+1)*(combinedWidth I b)^2:=by
    calc
      _≤30000000*((rankListBits I b C vs).value.length+1)*(combinedWidth I b)^2:=native
      _=30000000*(vs.length+1)*(combinedWidth I b)^2:=by rw [rank_list_length]
  simp only [Nat.one_mul,Nat.mul_assoc] at body stored zero one native' sq lin z5 r5 s5 feeBound scalar ⊢
  simp only [Nat.mul_left_comm ((N I+1)^5) 512000000] at scalar
  omega

end Preparation1A
end Ohlc
