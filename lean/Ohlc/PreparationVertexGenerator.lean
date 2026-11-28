import Ohlc.PreparationOuterGenerators

set_option autoImplicit false
namespace Ohlc
namespace PrepareBit
open Weighted Tropical Total Preparation Arithmetic Bit

theorem vertices_bits_sim (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) :
    Dominates (factor I b) (vertexWork I C) (verticesBits I C) := by
  have base := address_factor I b
  have live := (live_bits_sim I b fit C).2
  have before := (range_bits_sim I b (C.size+1) (by rw [C.size_eq]; exact Nat.le_refl _)).2
  have during := (range_bits_sim I b C.size (by rw [C.size_eq]; omega)).2
  let oldB := fun i => mapWork (fun l => (⟨Vertex.boundary i l,1⟩ : Work Vertex)) (liveWork I C).value
  let newB := fun i => mapBits vertexSize (addressWidth I)
    (fun l => makeBits vertexSize (addressWidth I) (.boundary i l)) (liveBits I C).value
  have bv : ∀i,(newB i).value=(oldB i).value := by
    intro i
    simp only [newB,oldB,map_bits_value,map_value,makeBits,live_bits_value]
  have bfields : ∀i,i≤N I → ∀v∈(newB i).value,VertexFields I v := by
    intro i hi v hv
    rw [bv] at hv
    dsimp only [oldB] at hv
    rw [map_value] at hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    exact ⟨hi,live_work_retained I C l hl⟩
  have boundary := flat_bits_sim vertexSize (addressWidth I) (factor I b) base oldB newB
    (rangeWork (C.size+1)).value (by
      intro i hi
      rw [range_value] at hi
      have index : i≤N I := by have h := List.mem_range.mp hi; rw [C.size_eq] at h; omega
      have cells : ∀l∈(liveWork I C).value,vertexSize (.boundary i l)+4*addressWidth I+4≤factor I b :=
        fun l hl => vertex_cell I b fit (.boundary i l) ⟨index,live_work_retained I C l hl⟩
      have mapped := map_bits_sim vertexSize (addressWidth I) (factor I b) base
        (fun l => (⟨Vertex.boundary i l,1⟩ : Work Vertex))
        (fun l => makeBits vertexSize (addressWidth I) (.boundary i l)) (liveWork I C).value
        (fun l hl => make_bits_sim _ _ _ _ (cells l hl)) (fun l hl => cells l hl)
      simpa only [newB,oldB,live_bits_value] using mapped)
    (by
      intro i hi v hv
      rw [range_value] at hi
      have index : i≤N I := by have h := List.mem_range.mp hi; rw [C.size_eq] at h; omega
      exact vertex_cell I b fit v (bfields i index v hv))
  let posts := fun i => [Vertex.postLoss i false,.postLoss i true]
  have pfields : ∀i,i<N I → ∀v∈posts i,VertexFields I v := by
    intro i hi v hv
    simp only [posts,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl <;> exact hi
  have post := flat_bits_sim vertexSize (addressWidth I) (factor I b) base
    (fun i => literal (posts i)) (fun i => literalBits vertexSize (addressWidth I) (posts i))
    (rangeWork C.size).value (by
      intro i hi
      rw [range_value] at hi
      have h := List.mem_range.mp hi
      rw [C.size_eq] at h
      exact literal_bits_sim _ _ _ (by omega) _ (fun v hv => vertex_cell I b fit v (pfields i h v hv)))
    (by
      intro i hi v hv
      rw [range_value] at hi
      rw [literal_bits_value] at hv
      have h := List.mem_range.mp hi
      rw [C.size_eq] at h
      exact vertex_cell I b fit v (pfields i h v hv))
  have ends := (literal_bits_sim vertexSize (addressWidth I) (factor I b) (by omega)
    [Vertex.terminal .live,.terminal .nonloss,.terminal .loss] (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl <;> exact vertex_cell I b fit _ trivial)).2
  have pcs : ∀v∈(flatWork (fun i => literal (posts i)) (rangeWork C.size).value).value,
      vertexSize v+4*addressWidth I+4≤factor I b := by
    intro v hv
    rw [flat_value,range_value] at hv
    obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp hv
    rw [literal_value] at hv
    have h := List.mem_range.mp hi
    rw [C.size_eq] at h
    exact vertex_cell I b fit v (pfields i h v hv)
  have bcs : ∀v∈(flatWork oldB (rangeWork (C.size+1)).value).value,
      vertexSize v+4*addressWidth I+4≤factor I b := by
    intro v hv
    rw [flat_value,range_value] at hv
    obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp hv
    have h := List.mem_range.mp hi
    rw [C.size_eq] at h
    rw [←bv i] at hv
    exact vertex_cell I b fit v (bfields i (by omega) v hv)
  have last := append_bits_bound vertexSize (addressWidth I) (factor I b) (by omega)
    (flatWork (fun i => literal (posts i)) (rangeWork C.size).value).value
    [Vertex.terminal .live,.terminal .nonloss,.terminal .loss] pcs
  have all := append_bits_bound vertexSize (addressWidth I) (factor I b) (by omega)
    (flatWork oldB (rangeWork (C.size+1)).value).value
    ((flatWork (fun i => literal (posts i)) (rangeWork C.size).value).value++
      [Vertex.terminal .live,.terminal .nonloss,.terminal .loss]) bcs
  refine ⟨vertices_bits_value I C,?_⟩
  have bd := boundary.2
  have pd := post.2
  have pval : (flatBits vertexSize (addressWidth I) (fun i => literalBits vertexSize (addressWidth I) (posts i))
      (rangeWork C.size).value).value=(flatWork (fun i => literal (posts i)) (rangeWork C.size).value).value :=
    post.1
  have bval : (flatBits vertexSize (addressWidth I) newB (rangeWork (C.size+1)).value).value=
      (flatWork oldB (rangeWork (C.size+1)).value).value := boundary.1
  dsimp only [verticesBits,vertexWork]
  simp only [range_bits_value,range_value,live_bits_value] at bd pd pval bval last all ⊢
  dsimp only [newB,oldB,posts] at bd pd pval bval last all
  simp only [live_bits_value] at bd bval
  simp only [live_bits_value,literal_bits_value,literal_value,append_bits_value,append_value]
  rw [pval,bval,append_charge,append_charge]
  simp only [append_value,List.length_append,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_left_comm (factor I b) 2,range_value] at last all ⊢
  omega

theorem vertex_generation_bit_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) :
    (verticesBits I C).bitOperations≤factor I b*(200*((C.size+1)*(C.critical.length+1))) :=
  Nat.le_trans (vertices_bits_sim I b fit C).2 (Nat.mul_le_mul_left _ (vertex_work_charge I C))

end PrepareBit
end Ohlc
