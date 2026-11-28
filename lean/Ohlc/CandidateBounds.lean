import Ohlc.CandidateWork

set_option autoImplicit false
namespace Ohlc
namespace Arithmetic
open Preparation Weighted Tropical

theorem square_size (s : Nat) : s+1≤(s+1)*(s+1) := by
  have h := Nat.mul_le_mul_left (s+1) (show 1≤s+1 by omega)
  simpa using h

theorem live_work_charge (I : Instance) (C : Cache I) :
    (liveWork I C).charge≤4*C.critical.length+4 := by
  have h := map_charge (fun h => (⟨Live.active h,1⟩ : Work Live)) C.critical 1
    (by intro h hh; exact Nat.le_refl 1)
  dsimp only [liveWork,consWork]
  omega

theorem source_inner_charge (I : Instance) (C : Cache I) (i : Nat) (l : Live) :
    (sourceInner I C i l).charge≤13*C.critical.length+4 := by
  have h := flat_charge (fun f => literal [Code.firstLoss i l f,.firstDisable i l f]) C.critical 5 2
    (by intro f hf; exact Nat.le_refl 5) (by intro f hf; exact Nat.le_refl 2)
  dsimp only [sourceInner,consWork]
  omega

theorem source_work_charge (I : Instance) (C : Cache I) (i : Nat) :
    (sourceWork I C i).charge≤40*((C.critical.length+1)*(C.critical.length+1)) := by
  let s := C.critical.length
  have body := flat_charge (sourceInner I C i) (liveWork I C).value (13*s+4) (1+2*s)
    (fun l _ => source_inner_charge I C i l)
    (fun l _ => Nat.le_of_eq (source_inner_length I C i l))
  rw [live_work_length] at body
  have small : 13*s+4+2*(1+2*s)+4≤27*(s+1) := by omega
  have prod := Nat.mul_le_mul_left (s+1) small
  rw [Nat.mul_left_comm (s+1) 27 (s+1)] at prod
  have live := live_work_charge I C
  have square := square_size s
  change (sourceWork I C i).charge≤40*((s+1)*(s+1))
  dsimp only [sourceWork]
  change (liveWork I C).charge+(flatWork (sourceInner I C i) (liveWork I C).value).charge+3≤_
  change (liveWork I C).charge≤4*s+4 at live
  dsimp only [s] at *
  omega

theorem repeat_work_charge (I : Instance) (C : Cache I) (i : Nat) :
    (repeatWork I C i).charge≤29*C.critical.length+1 := by
  let f := fun p => literal [Code.repeatLoss i false p,.repeatLoss i true p,
    .repeatDisable i false p,.repeatDisable i true p,.finishActive i false p,.finishActive i true p]
  have h := flat_charge f C.critical 13 6
    (by intro p hp; exact Nat.le_refl 13) (by intro p hp; exact Nat.le_refl 6)
  change (flatWork f C.critical).charge≤C.critical.length*29+1 at h
  change (flatWork f C.critical).charge≤29*C.critical.length+1
  omega

theorem source_length_bound (I : Instance) (C : Cache I) (i : Nat) :
    (sourceWork I C i).value.length≤2*((C.critical.length+1)*(C.critical.length+1)) := by
  rw [source_work_length]
  have h := Nat.mul_le_mul_left (C.critical.length+1)
    (show 1+2*C.critical.length≤2*(C.critical.length+1) by omega)
  simpa only [Nat.mul_left_comm _ 2 _] using h

theorem candle_work_charge (I : Instance) (C : Cache I) (i : Nat) :
    (candleWork I C i).charge≤100*((C.critical.length+1)*(C.critical.length+1)) := by
  have src := source_work_charge I C i
  have rep := repeat_work_charge I C i
  have len := source_length_bound I C i
  have twice := Nat.mul_le_mul_left 2 len
  have square := square_size C.critical.length
  dsimp only [candleWork]
  rw [append_charge,append_charge,repeat_work_length]
  simp only [literal,List.length_cons,List.length_nil]
  omega

theorem candle_length_bound (I : Instance) (C : Cache I) (i : Nat) :
    (candleWork I C i).value.length≤10*((C.critical.length+1)*(C.critical.length+1)) := by
  have src := source_length_bound I C i
  have square := square_size C.critical.length
  simp only [candleWork,append_value,List.length_append,literal,List.length_cons,List.length_nil]
  rw [repeat_work_length]
  omega

theorem vertex_work_charge (I : Instance) (C : Cache I) :
    (vertexWork I C).charge≤200*((C.size+1)*(C.critical.length+1)) := by
  let n := C.size
  let s := C.critical.length
  let L := s+1
  let R := (n+1)*L
  have ln : L≤R := by
    have h := Nat.mul_le_mul_right L (show 1≤n+1 by omega); simpa only [Nat.one_mul] using h
  have rn : n+1≤R := by
    have h := Nat.mul_le_mul_left (n+1) (show 1≤L by dsimp [L]; omega); simpa using h
  have rp : 1≤R := by omega
  have live := live_work_charge I C
  have rows : ∀ i : Nat,
      (mapWork (fun l => (⟨Vertex.boundary i l,1⟩ : Work Vertex)) (liveWork I C).value).charge≤4*L+1 := by
    intro i
    have h := map_charge (fun l => (⟨Vertex.boundary i l,1⟩ : Work Vertex)) (liveWork I C).value 1
      (by intro l hl; exact Nat.le_refl 1)
    rw [live_work_length] at h
    dsimp only [L,s]
    omega
  have lens : ∀ i : Nat,
      (mapWork (fun l => (⟨Vertex.boundary i l,1⟩ : Work Vertex)) (liveWork I C).value).value.length=L := by
    intro i; simp only [map_value,List.length_map,live_work_length]; rfl
  have range1 : (rangeWork (n+1)).value.length=n+1 := by rw [range_value,List.length_range]
  have range0 : (rangeWork n).value.length=n := by rw [range_value,List.length_range]
  have boundary := flat_charge
    (fun i => mapWork (fun l => (⟨Vertex.boundary i l,1⟩ : Work Vertex)) (liveWork I C).value)
    (rangeWork (n+1)).value (4*L+1) L (fun i _ => rows i) (fun i _ => Nat.le_of_eq (lens i))
  rw [range1] at boundary
  have small : 4*L+1+2*L+4≤11*L := by dsimp [L]; omega
  have mul := Nat.mul_le_mul_left (n+1) small
  rw [Nat.mul_left_comm (n+1) 11 L] at mul
  have bbound : (flatWork (fun i => mapWork (fun l => (⟨Vertex.boundary i l,1⟩ : Work Vertex))
      (liveWork I C).value) (rangeWork (n+1)).value).charge≤12*R := by
    dsimp only [R] at *
    omega
  have post := flat_charge (fun i => literal [Vertex.postLoss i false,.postLoss i true])
    (rangeWork n).value 5 2
    (by intro i hi; exact Nat.le_refl 5) (by intro i hi; exact Nat.le_refl 2)
  rw [range0] at post
  have blen := Weighted.flat_length (rangeWork (n+1)).value
    (fun i => (mapWork (fun l => (⟨Vertex.boundary i l,1⟩ : Work Vertex)) (liveWork I C).value).value)
    L (fun i _ => lens i)
  rw [range1] at blen
  have plen := Weighted.flat_length (rangeWork n).value
    (fun i => [Vertex.postLoss i false,.postLoss i true]) 2 (by intro i hi; rfl)
  rw [range0] at plen
  dsimp only [vertexWork]
  rw [range_charge,range_charge,append_charge,append_charge]
  simp only [flat_value,map_value,literal_value,literal_charge,List.length_cons,List.length_nil] at blen plen ⊢
  rw [blen,plen]
  change _≤200*R
  change (liveWork I C).charge≤4*s+4 at live
  dsimp only [n,s,L,R] at *
  omega

theorem candidates_work_charge (I : Instance) (C : Cache I) (c : Component) :
    (candidatesWork I C c).charge≤400*((C.size+1)*((C.critical.length+1)*(C.critical.length+1))) := by
  let n := C.size
  let s := C.critical.length
  let L := s+1
  let Q := (n+1)*(L*L)
  have square : L≤L*L := square_size s
  have lq : L*L≤Q := by
    have h := Nat.mul_le_mul_right (L*L) (show 1≤n+1 by omega); simpa using h
  have nq : n+1≤Q := by
    have h := Nat.mul_le_mul_left (n+1) (show 1≤L*L by
      have pos : 1≤L := by dsimp [L]; omega
      omega); simpa using h
  have pq : 1≤Q := by omega
  have lsmall : L≤Q := by omega
  have range0 : (rangeWork n).value.length=n := by rw [range_value,List.length_range]
  have all := flat_charge (candleWork I C) (rangeWork n).value (100*(L*L)) (10*(L*L))
    (fun i _ => candle_work_charge I C i) (fun i _ => candle_length_bound I C i)
  rw [range0] at all
  have inner : 100*(L*L)+2*(10*(L*L))+4≤124*(L*L) := by omega
  have p := Nat.mul_le_mul (show n≤n+1 by omega) inner
  rw [Nat.mul_left_comm (n+1) 124 (L*L)] at p
  have cb : (flatWork (candleWork I C) (rangeWork n).value).charge≤125*Q := by
    dsimp only [Q] at *
    omega
  have live := live_work_charge I C
  have marks := map_charge (fun l => (⟨Code.marking l,1⟩ : Work Code)) (liveWork I C).value 1
    (by intro l hl; exact Nat.le_refl 1)
  rw [live_work_length] at marks
  have size : ((rangeWork n).value.flatMap (fun i => (candleWork I C i).value)).length≤10*Q := by
    have exactLenBound : ∀ xs : List Nat,
        (xs.flatMap (fun i => (candleWork I C i).value)).length≤xs.length*(10*(L*L)) := by
      intro xs
      induction xs with
      | nil => simp
      | cons i xs ih =>
        have h := candle_length_bound I C i
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
        dsimp only [L,s] at *
        omega
    have h := exactLenBound (rangeWork n).value
    rw [range0] at h
    have h2 := Nat.mul_le_mul_right (10*(L*L)) (show n≤n+1 by omega)
    rw [Nat.mul_left_comm (n+1) 10 (L*L)] at h2
    omega
  have ml : (mapWork (fun l => (⟨Code.marking l,1⟩ : Work Code)) (liveWork I C).value).value.length=L := by
    simp only [map_value,List.length_map,live_work_length]; rfl
  change (liveWork I C).charge≤4*s+4 at live
  dsimp only [candidatesWork]
  rw [range_charge,append_charge,append_charge]
  simp only [append_value,List.length_append,flat_value,ml]
  cases pad : mayPad c <;> simp only [Bool.false_eq_true,if_false,ite_true,literal_charge,List.length_cons,List.length_nil]
  all_goals
    change _≤400*Q
    dsimp only [n,s,L,Q] at *
    omega

end Arithmetic
end Ohlc
