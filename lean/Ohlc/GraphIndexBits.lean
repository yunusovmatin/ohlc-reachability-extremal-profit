import Ohlc.GraphVertices

set_option autoImplicit false
namespace Ohlc
namespace GraphBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit

theorem index_width (I : Instance) (b i : Nat) (hi : i≤32*(N I+1)^2) : natWidth i≤wordBudget I b := by
  have squared := Nat.pow_le_pow_left (count_power_bound I) 2
  have bound := Nat.mul_le_mul_left 32 squared
  have power : 32*(2^(countLog I))^2=2^(2*countLog I+5) := by
    calc
      _=32*2^(countLog I*2) := by rw [Nat.pow_mul]
      _=32*2^(2*countLog I) := by rw [Nat.mul_comm (countLog I) 2]
      _=2^(2*countLog I)*2^5 := by rw [Nat.mul_comm 32]
      _=2^(2*countLog I+5) := (Nat.pow_add _ _ _).symm
  rw [power] at bound
  have width := nat_width_at_power i (2*countLog I+5) (Nat.le_trans hi bound)
  dsimp only [wordBudget]; omega

def lookupBits (I : Instance) (b : Nat) (vs : List Vertex) (x : Vertex) (mem : x∈vs) : BitWork (Fin vs.length) :=
  match vs with
  | [] => False.elim (List.not_mem_nil mem)
  | y::ys =>
      let test := equalityBits (wordBudget I b) x y
      if hit : test.value=true then
        ⟨⟨0,by simp⟩,test.bitOperations+4*natFieldBits 0+12*wordBudget I b+32⟩
      else
        let unequal : x≠y := fun h => hit ((equality_bits_value _ _ _).mpr h)
        let tail := lookupBits I b ys x ((List.mem_cons.mp mem).resolve_left unequal)
        let next := indexAddBits tail.value.val 1
        ⟨⟨next.value,by have h := tail.value.isLt; dsimp only [next,indexAddBits]; simp only [List.length_cons]; omega⟩,
          test.bitOperations+tail.bitOperations+next.bitOperations+
          4*natFieldBits next.value+12*wordBudget I b+32⟩

theorem lookup_bits_value (I : Instance) (b : Nat) (vs : List Vertex) (x : Vertex) (mem : x∈vs) :
    (lookupBits I b vs x mem).value=(lookupWork vs x mem).value := by
  induction vs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons y ys ih =>
    by_cases eq : x=y <;> simp [lookupBits,equalityBits,lookupWork,eq,ih,indexAddBits,Fin.succ]

theorem lookup_bits_decodes (I : Instance) (b : Nat) (vs : List Vertex) (x : Vertex) (mem : x∈vs) :
    vs[(lookupBits I b vs x mem).value.val]=x := by
  rw [lookup_bits_value,lookup_work_value]
  exact Bridge.locate_value vs x mem

theorem lookup_bits_bound (I : Instance) (b : Nat) (vs : List Vertex) (x : Vertex) (mem : x∈vs)
    (size : vs.length≤32*(N I+1)^2) (key : VertexBound (N I) (2^b) x)
    (all : ∀v∈vs,VertexBound (N I) (2^b) v) :
    (lookupBits I b vs x mem).bitOperations≤22000*(vs.length+1)*(wordBudget I b)^2 := by
  have sq := square_controls _ (budget_positive I b)
  have one : natWidth 1≤wordBudget I b := by rw [natural_one_width]; exact budget_positive I b
  have zero : natWidth 0≤wordBudget I b := Nat.le_trans (nat_width_mono (by decide : 0≤1)) one
  induction vs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons y ys ih =>
    have cmp := equality_bits_bound I b x y key (all y List.mem_cons_self)
    dsimp only [lookupBits]
    split
    · dsimp only [natFieldBits]
      simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
      omega
    · rename_i no
      have unequal : x≠y := fun h => no ((equality_bits_value _ _ _).mpr h)
      let hm := (List.mem_cons.mp mem).resolve_left unequal
      have ysbound : ys.length≤32*(N I+1)^2 := by simp only [List.length_cons] at size; omega
      have tail := ih hm ysbound (fun v hv => all v (List.mem_cons_of_mem y hv))
      have tailIndex := (lookupBits I b ys x hm).value.isLt
      have iw := index_width I b (lookupBits I b ys x hm).value.val (by omega)
      have nextw := index_width I b ((lookupBits I b ys x hm).value.val+1) (by omega)
      have next := school_linear_bound _ _ (wordBudget I b) (budget_positive I b) iw one
      dsimp only [indexAddBits,natFieldBits]
      simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at tail ⊢
      omega

structure IndexedFront (I : Instance) (c : Component) where
  vertices : List Vertex
  agrees : vertices=Bridge.vertices I
  start : Fin vertices.length
  finish : Fin vertices.length

def indexFront (I : Instance) (b : Nat) (C : Cache I) (c : Component) : BitWork (IndexedFront I c) :=
  let vs := indexedVertices I b C
  let agrees := indexed_vertices_agree I b C
  let start := lookupBits I b vs.value sourceVertex (by rw [agrees]; exact (Bridge.vertex_mem I _).mpr (source_valid I))
  let finish := lookupBits I b vs.value (.terminal c.terminal) (by rw [agrees]; exact (Bridge.vertex_mem I _).mpr trivial)
  ⟨⟨vs.value,agrees,start.value,finish.value⟩,vs.bitOperations+start.bitOperations+finish.bitOperations+
    4*natFieldBits start.value.val+4*natFieldBits finish.value.val+20*wordBudget I b+64⟩

theorem index_front_vertices (I : Instance) (b : Nat) (C : Cache I) (c : Component) :
    (indexFront I b C c).value.vertices=(verticesWork I C).value := indexed_vertices_value I b C

theorem index_front_start (I : Instance) (b : Nat) (C : Cache I) (c : Component) :
    (indexFront I b C c).value.vertices[(indexFront I b C c).value.start.val]=sourceVertex := lookup_bits_decodes _ _ _ _ _

theorem index_front_finish (I : Instance) (b : Nat) (C : Cache I) (c : Component) :
    (indexFront I b C c).value.vertices[(indexFront I b C c).value.finish.val]=.terminal c.terminal := lookup_bits_decodes _ _ _ _ _

theorem index_front_counter (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (c : Component) :
    (indexFront I b C c).bitOperations≤(indexedVertices I b C).bitOperations+
      50000*((indexedVertices I b C).value.length+1)*(wordBudget I b)^2 := by
  let vs := (indexedVertices I b C).value
  have all : ∀v∈vs,VertexBound (N I) (2^b) v := indexed_vertex_bound I b fit C
  have size : vs.length≤32*(N I+1)^2 := indexed_vertices_length I b C
  let sm : sourceVertex∈vs := by rw [show vs=Bridge.vertices I from indexed_vertices_agree I b C]; exact (Bridge.vertex_mem I _).mpr (source_valid I)
  let fm : Vertex.terminal c.terminal∈vs := by rw [show vs=Bridge.vertices I from indexed_vertices_agree I b C]; exact (Bridge.vertex_mem I _).mpr trivial
  have s := lookup_bits_bound I b vs sourceVertex sm size ⟨Nat.zero_le _,by trivial⟩ all
  have f := lookup_bits_bound I b vs (.terminal c.terminal) fm size (by trivial) all
  have sw := index_width I b (lookupBits I b vs sourceVertex sm).value.val
    (by have h := (lookupBits I b vs sourceVertex sm).value.isLt; omega)
  have fw := index_width I b (lookupBits I b vs (.terminal c.terminal) fm).value.val
    (by have h := (lookupBits I b vs (.terminal c.terminal) fm).value.isLt; omega)
  have sq := square_controls _ (budget_positive I b)
  dsimp only [indexFront,natFieldBits]
  dsimp only [vs] at s f sw fw
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at s f ⊢
  omega

end GraphBit
end Ohlc
