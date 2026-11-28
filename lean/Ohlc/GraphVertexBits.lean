import Ohlc.EagerFinal

set_option autoImplicit false
namespace Ohlc
namespace GraphBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit

/-- Variable-width encoded equality, not a unit-cost structural comparison. -/
def equalityBits (a : Nat) (x y : Vertex) : BitWork Bool :=
  ⟨decide (x=y),school (vertexSize x) (vertexSize y)+
    4*vertexSize x+4*vertexSize y+12*a+32⟩

theorem equality_bits_value (a : Nat) (x y : Vertex) :
    (equalityBits a x y).value=true ↔ x=y := by simp only [equalityBits,decide_eq_true_eq]

theorem equality_bits_bound (I : Instance) (b : Nat) (x y : Vertex)
    (hx : VertexBound (N I) (2^b) x) (hy : VertexBound (N I) (2^b) y) :
    (equalityBits (wordBudget I b) x y).bitOperations≤20000*(wordBudget I b)^2 := by
  have xs := vertex_size_bound I b x hx
  have ys := vertex_size_bound I b y hy
  have positive := budget_positive I b
  have square := square_controls _ positive
  have sum : vertexSize x+vertexSize y+1≤29*wordBudget I b := by omega
  have sq := Nat.pow_le_pow_left sum 2
  rw [Nat.mul_pow] at sq
  have op := Nat.mul_le_mul_left 8 sq
  dsimp only [equalityBits,school]
  simp only [Nat.reducePow,Nat.mul_assoc] at op ⊢
  omega

def filterBits (I : Instance) (b : Nat) (C : Cache I) : List Vertex → BitWork (List Vertex)
  | [] => ⟨[],12*wordBudget I b+32⟩
  | v::vs =>
      let test := validBits I C v
      let tail := filterBits I b C vs
      let copied := consBits vertexSize (wordBudget I b) v tail
      ⟨if test.value then copied.value else tail.value,
        test.bitOperations+copied.bitOperations+12*wordBudget I b+32⟩

theorem filter_bits_value (I : Instance) (b : Nat) (C : Cache I) (vs : List Vertex) :
    (filterBits I b C vs).value=(filtered I C vs).value := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [filterBits,filtered,valid_bits_value,consBits,ih]

theorem filter_bits_member (I : Instance) (b : Nat) (C : Cache I) (vs : List Vertex) (x : Vertex)
    (hx : x∈(filterBits I b C vs).value) : x∈vs := by
  rw [filter_bits_value,filtered_value] at hx
  exact (List.mem_filter.mp hx).1

theorem filter_bits_length (I : Instance) (b : Nat) (C : Cache I) (vs : List Vertex) :
    (filterBits I b C vs).value.length≤vs.length := by
  rw [filter_bits_value,filtered_value]
  exact List.length_filter_le _ _

theorem filter_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (vs : List Vertex)
    (all : ∀v∈vs,VertexBound (N I) (2^b) v) :
    (filterBits I b C vs).bitOperations≤60000*(vs.length+1)*(N I+1)*(wordBudget I b)^2 := by
  have square := square_controls _ (budget_positive I b)
  induction vs with
  | nil =>
    dsimp only [filterBits,List.length_nil]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  | cons v vs ih =>
    have vertex := all v List.mem_cons_self
    have size := vertex_size_bound I b v vertex
    have check := valid_bits_bound I b fit C v vertex
    have tail := ih (fun x hx => all x (List.mem_cons_of_mem v hx))
    dsimp only [filterBits,consBits]
    simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at tail check ⊢
    omega

def memberBits (a : Nat) (x : Vertex) : List Vertex → BitWork Bool
  | [] => ⟨false,12*a+32⟩
  | y::ys =>
      let test := equalityBits a x y
      if test.value then ⟨true,test.bitOperations+12*a+32⟩ else
        let tail := memberBits a x ys
        ⟨tail.value,test.bitOperations+tail.bitOperations+12*a+32⟩

theorem member_bits_value (a : Nat) (x : Vertex) (vs : List Vertex) :
    (memberBits a x vs).value=(vertexMember x vs).value := by
  induction vs with
  | nil => rfl
  | cons v vs ih => by_cases h : x=v <;> simp only [memberBits,equalityBits,vertexMember,h,
      decide_true,decide_false,Bool.true_eq,Bool.false_eq_true,if_true,if_false,ih]

theorem member_bits_bound (I : Instance) (b : Nat) (x : Vertex) (hx : VertexBound (N I) (2^b) x)
    (vs : List Vertex) (all : ∀v∈vs,VertexBound (N I) (2^b) v) :
    (memberBits (wordBudget I b) x vs).bitOperations≤21000*(vs.length+1)*(wordBudget I b)^2 := by
  have square := square_controls _ (budget_positive I b)
  induction vs with
  | nil => dsimp only [memberBits,List.length_nil]; omega
  | cons v vs ih =>
    have cmp := equality_bits_bound I b x v hx (all v List.mem_cons_self)
    have tail := ih (fun y hy => all y (List.mem_cons_of_mem v hy))
    dsimp only [memberBits]
    split <;> simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at tail ⊢ <;> omega

def uniqueBits (a : Nat) : List Vertex → BitWork (List Vertex)
  | [] => ⟨[],12*a+32⟩
  | v::vs =>
      let tail := uniqueBits a vs
      let member := memberBits a v tail.value
      ⟨if member.value then tail.value else v::tail.value,
        tail.bitOperations+member.bitOperations+
          (if member.value then 0 else vertexSize v+4*a+4)+12*a+32⟩

theorem unique_bits_value (a : Nat) (vs : List Vertex) :
    (uniqueBits a vs).value=(uniqueWork vs).value := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [uniqueBits,uniqueWork,ih,member_bits_value]

theorem unique_bits_member (a : Nat) (vs : List Vertex) (x : Vertex)
    (hx : x∈(uniqueBits a vs).value) : x∈vs := by
  induction vs with
  | nil => contradiction
  | cons v vs ih =>
    dsimp only [uniqueBits] at hx
    split at hx
    · exact List.mem_cons_of_mem v (ih hx)
    · rcases List.mem_cons.mp hx with rfl | tail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem v (ih tail)

theorem unique_bits_length (a : Nat) (vs : List Vertex) : (uniqueBits a vs).value.length≤vs.length := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih => dsimp only [uniqueBits]; split <;> simp only [List.length_cons] <;> omega

theorem unique_bits_bound (I : Instance) (b : Nat) (vs : List Vertex)
    (all : ∀v∈vs,VertexBound (N I) (2^b) v) :
    (uniqueBits (wordBudget I b) vs).bitOperations≤30000*(vs.length+1)^2*(wordBudget I b)^2 := by
  have square := square_controls _ (budget_positive I b)
  induction vs with
  | nil => dsimp only [uniqueBits,List.length_nil]; omega
  | cons v vs ih =>
    have vertex := all v List.mem_cons_self
    have tail := ih (fun y hy => all y (List.mem_cons_of_mem v hy))
    have size := vertex_size_bound I b v vertex
    have mem := member_bits_bound I b v vertex (uniqueBits (wordBudget I b) vs).value
      (fun x hx => all x (List.mem_cons_of_mem v (unique_bits_member _ vs x hx)))
    have length := unique_bits_length (wordBudget I b) vs
    have counted := Nat.mul_le_mul_right ((wordBudget I b)^2) (Nat.mul_le_mul_left 21000 (Nat.add_le_add_right length 1))
    have scan := Nat.le_trans mem counted
    dsimp only [uniqueBits]
    split <;> simp only [List.length_cons,Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.one_mul,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at tail scan square ⊢ <;> omega

end GraphBit
end Ohlc
