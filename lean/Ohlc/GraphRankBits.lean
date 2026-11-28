import Ohlc.GraphAddressCheck

set_option autoImplicit false
namespace Ohlc
namespace GraphBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit

def rankBits (I : Instance) (b : Nat) (C : Cache I) (v : Vertex) : BitWork Nat :=
  let i := match v with
    | .boundary i _ | .postLoss i _ => i
    | .terminal _ => C.size
  let doubled := indexAddBits i i
  let result := match v with
    | .boundary _ _ => doubled
    | _ => let next := indexAddBits doubled.value 1
           ⟨next.value,doubled.bitOperations+next.bitOperations⟩
  ⟨result.value,result.bitOperations+4*vertexSize v+4*natFieldBits result.value+12*wordBudget I b+32⟩

theorem rank_bits_value (I : Instance) (b : Nat) (C : Cache I) (v : Vertex) :
    (rankBits I b C v).value=rankValue I C v := by
  cases v <;> dsimp only [rankBits,indexAddBits,rankValue] <;> omega

theorem rank_value_bound (I : Instance) (C : Cache I) (v : Vertex) (hv : ∃m,VertexBound (N I) m v) :
    rankValue I C v≤2*N I+1 := by
  obtain ⟨m,hv⟩ := hv
  cases v with
  | boundary i l => have hi := hv.1; dsimp only [rankValue]; omega
  | postLoss i z => change i≤N I at hv; dsimp only [rankValue]; omega
  | terminal t => dsimp only [rankValue]; rw [C.size_eq]; omega

theorem rank_width (I : Instance) (b r : Nat) (hr : r≤2*N I+1) : natWidth r≤wordBudget I b := by
  have count := count_power_bound I
  have limit : r≤2^(countLog I+1) := by rw [Nat.pow_succ]; omega
  have width := nat_width_at_power r _ limit
  dsimp only [wordBudget]; omega

theorem rank_bits_bound (I : Instance) (b : Nat) (C : Cache I) (v : Vertex) (hv : VertexBound (N I) (2^b) v) :
    (rankBits I b C v).bitOperations≤1000*(wordBudget I b)^2 := by
  have size := vertex_size_bound I b v hv
  have sq := square_controls _ (budget_positive I b)
  have result : natWidth (rankBits I b C v).value≤wordBudget I b := by
    rw [rank_bits_value]; exact rank_width I b _ (rank_value_bound I C v ⟨_,hv⟩)
  have one : natWidth 1≤wordBudget I b := by rw [natural_one_width]; exact budget_positive I b
  cases v with
  | boundary i l =>
    have iw := bounded_index_width I b i (by have hi := hv.1; omega)
    have add := school_linear_bound _ _ _ (budget_positive I b) iw iw
    dsimp only [rankBits,indexAddBits,natFieldBits] at result ⊢
    omega
  | postLoss i z =>
    have iw := bounded_index_width I b i (by change i≤N I at hv; omega)
    have dw := rank_width I b (i+i) (by change i≤N I at hv; omega)
    have add := school_linear_bound _ _ _ (budget_positive I b) iw iw
    have step := school_linear_bound _ _ _ (budget_positive I b) dw one
    dsimp only [rankBits,indexAddBits,natFieldBits] at result ⊢
    omega
  | terminal t =>
    have iw := bounded_index_width I b C.size (by rw [C.size_eq]; omega)
    have dw := rank_width I b (C.size+C.size) (by rw [C.size_eq]; omega)
    have add := school_linear_bound _ _ _ (budget_positive I b) iw iw
    have step := school_linear_bound _ _ _ (budget_positive I b) dw one
    dsimp only [rankBits,indexAddBits,natFieldBits] at result ⊢
    omega

/-- List-valued rank generation. Vector packing/storage is explicitly separate. -/
def rankListBits (I : Instance) (b : Nat) (C : Cache I) : List Vertex → BitWork (List Nat)
  | [] => ⟨[],12*wordBudget I b+32⟩
  | v::vs =>
      let label := rankBits I b C v
      let tail := rankListBits I b C vs
      ⟨label.value::tail.value,label.bitOperations+tail.bitOperations+
        natFieldBits label.value+12*wordBudget I b+32⟩

theorem rank_list_value (I : Instance) (b : Nat) (C : Cache I) (vs : List Vertex) :
    (rankListBits I b C vs).value=vs.map (rankValue I C) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [rankListBits,rank_bits_value,List.map_cons,ih]

theorem rank_list_length (I : Instance) (b : Nat) (C : Cache I) (vs : List Vertex) :
    (rankListBits I b C vs).value.length=vs.length := by rw [rank_list_value,List.length_map]

theorem rank_list_bound (I : Instance) (b : Nat) (C : Cache I) (vs : List Vertex)
    (all : ∀v∈vs,VertexBound (N I) (2^b) v) :
    (rankListBits I b C vs).bitOperations≤2000*(vs.length+1)*(wordBudget I b)^2 := by
  have sq := square_controls _ (budget_positive I b)
  induction vs with
  | nil => dsimp only [rankListBits,List.length_nil]; omega
  | cons v vs ih =>
    have vertex := all v List.mem_cons_self
    have label := rank_bits_bound I b C v vertex
    have width : natWidth (rankBits I b C v).value≤wordBudget I b := by
      rw [rank_bits_value]; exact rank_width I b _ (rank_value_bound I C v ⟨_,vertex⟩)
    have tail := ih (fun x hx => all x (List.mem_cons_of_mem v hx))
    dsimp only [rankListBits,natFieldBits]
    simp only [List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at tail ⊢
    omega

theorem rank_list_at (I : Instance) (b : Nat) (C : Cache I) (vs : List Vertex) (i : Fin vs.length) :
    (rankListBits I b C vs).value[i.val]'(by rw [rank_list_length]; exact i.isLt)=(ranksWork I C vs).value[i] := by
  simp [rank_list_value,ranks_work_value,Preparation.ranks]

theorem generated_zero_edge_order (I : Instance) (b : Nat) (C : Cache I) (e : Code) (zero : resource e=0) :
    (rankBits I b C (source I e)).value<(rankBits I b C (target I e)).value := by
  rw [rank_bits_value,rank_bits_value,rank_agrees,rank_agrees]
  exact zero_code_rank I e zero

end GraphBit
end Ohlc
