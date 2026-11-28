import Ohlc.PreparationGeneratorBits

set_option autoImplicit false
namespace Ohlc
namespace PrepareBit
open Weighted Tropical Total Preparation Arithmetic Bit

def factor (I : Instance) (b : Nat) : Nat := 1000*(wordBudget I b)^2

theorem address_budget (I : Instance) (b : Nat) : addressWidth I≤wordBudget I b := by
  dsimp only [addressWidth,wordBudget]; omega

theorem address_factor (I : Instance) (b : Nat) : 4*addressWidth I+4≤factor I b := by
  have p := budget_positive I b
  have c := square_controls _ p
  have a := address_budget I b
  dsimp only [factor]
  omega

theorem live_cell (I : Instance) (b : Nat) (fit : InputFits I b) (l : Live) (ret : liveRetained I l) :
    liveSize l+4*addressWidth I+4≤factor I b := by
  have size := retained_size_bound I b fit l ret
  have ctrl := square_controls _ (budget_positive I b)
  have address := address_budget I b
  dsimp only [factor]
  omega

theorem code_cell (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code) (f : CodeFields I e) :
    codeSize e+4*addressWidth I+4≤factor I b := by
  have size := generated_code_size I b fit e f
  have ctrl := square_controls _ (budget_positive I b)
  have address := address_budget I b
  dsimp only [factor]
  omega

theorem vertex_cell (I : Instance) (b : Nat) (fit : InputFits I b) (v : Vertex) (f : VertexFields I v) :
    vertexSize v+4*addressWidth I+4≤factor I b := by
  have size := generated_vertex_size I b fit v f
  have ctrl := square_controls _ (budget_positive I b)
  have address := address_budget I b
  dsimp only [factor]
  omega

theorem make_bits_sim {α : Type} (enc : α → Nat) (a F : Nat) (x : α)
    (cell : enc x+4*a+4≤F) : Dominates F (⟨x,1⟩ : Work α) (makeBits enc a x) := by
  constructor
  · rfl
  · dsimp only [makeBits]; omega

theorem cons_bits_sim {α : Type} (enc : α → Nat) (a F : Nat) (x : α) (old : Work (List α))
    (next : BitWork (List α)) (tail : Dominates F old next) (cell : enc x+4*a+4≤F) :
    Dominates F (consWork x old) (consBits enc a x next) := by
  constructor
  · simp only [consBits,consWork,tail.1]
  · have h := tail.2
    dsimp only [consBits,consWork]
    simp only [Nat.mul_add]
    omega

theorem append_bits_sim {α : Type} (enc : α → Nat) (a F : Nat) (base : a+2≤F) (xs ys : List α)
    (cells : ∀x∈xs,enc x+4*a+4≤F) : Dominates F (appendWork xs ys) (appendBits enc a xs ys) := by
  have bound := append_bits_bound enc a F base xs ys cells
  constructor
  · rw [append_bits_value,append_value]
  · rw [append_charge]
    have mono := Nat.mul_le_mul_left F (show xs.length+1≤2*xs.length+1 by omega)
    exact Nat.le_trans bound mono

theorem range_loop_bits_sim (a w n : Nat) (address : a≤w) (positive : 1≤w) (size : natWidth n≤w)
    (acc : List Nat) : Dominates (1000*w^2) (rangeLoop n acc) (rangeLoopBits a n acc) := by
  have control := square_controls w positive
  induction n generalizing acc with
  | zero =>
    refine ⟨rfl,?_⟩
    dsimp only [rangeLoop,rangeLoopBits]
    omega
  | succ n ih =>
    have small := Nat.le_trans (nat_width_mono (show n≤n+1 by omega)) size
    have tail := ih small (n::acc)
    have step := school_linear_bound (natWidth (n+1)) (natWidth 1) w positive size
      (by rw [natural_one_width]; exact positive)
    refine ⟨range_loop_bits_value a (n+1) acc,?_⟩
    have t := tail.2
    dsimp only [rangeLoop,rangeLoopBits,natFieldBits]
    simp only [Nat.mul_add] at ⊢
    omega

theorem range_bits_sim (I : Instance) (b n : Nat) (small : n≤N I+1) :
    Dominates (factor I b) (rangeWork n) (rangeBits (addressWidth I) n) :=
  range_loop_bits_sim _ _ _ (address_budget I b) (budget_positive I b) (bounded_index_width I b n small) []

theorem live_bits_sim (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) :
    Dominates (factor I b) (liveWork I C) (liveBits I C) := by
  have base := address_factor I b
  have cells : ∀h∈C.critical,liveSize (.active h)+4*addressWidth I+4≤factor I b := by
    intro h hh
    apply live_cell I b fit (.active h)
    simpa only [liveRetained,C.critical_eq] using hh
  have mapped := map_bits_sim liveSize (addressWidth I) (factor I b) base
    (fun h => (⟨Live.active h,1⟩ : Work Live)) (fun h => makeBits liveSize (addressWidth I) (.active h))
    C.critical (fun h hh => make_bits_sim _ _ _ _ (cells h hh)) (fun h hh => cells h hh)
  exact cons_bits_sim _ _ _ .waiting _ _ mapped (live_cell I b fit .waiting trivial)

theorem source_inner_bits_sim (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (i : Nat) (hi : i<N I) (l : Live) (ret : liveRetained I l) :
    Dominates (factor I b) (sourceInner I C i l) (sourceInnerBits I C i l) := by
  have base := address_factor I b
  have cells : ∀f∈C.critical,∀e∈[Code.firstLoss i l f,.firstDisable i l f],
      codeSize e+4*addressWidth I+4≤factor I b := by
    intro f hf e he
    have crit : f∈I.critical := by simpa only [C.critical_eq] using hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> exact code_cell I b fit _ ⟨hi,ret,crit⟩
  have flat := flat_bits_sim codeSize (addressWidth I) (factor I b) base
    (fun f => literal [Code.firstLoss i l f,.firstDisable i l f])
    (fun f => literalBits codeSize (addressWidth I) [Code.firstLoss i l f,.firstDisable i l f]) C.critical
    (fun f hf => literal_bits_sim _ _ _ (by omega) _ (cells f hf))
    (fun f hf e he => cells f hf e (by simpa only [literal_bits_value] using he))
  exact cons_bits_sim _ _ _ (.noStop i l) _ _ flat (code_cell I b fit (.noStop i l) ⟨hi,ret⟩)

theorem repeat_bits_sim (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (i : Nat) (hi : i<N I) : Dominates (factor I b) (repeatWork I C i) (repeatBits I C i) := by
  have base := address_factor I b
  let codes := fun f => [Code.repeatLoss i false f,.repeatLoss i true f,.repeatDisable i false f,
    .repeatDisable i true f,.finishActive i false f,.finishActive i true f]
  have cells : ∀f∈C.critical,∀e∈codes f,codeSize e+4*addressWidth I+4≤factor I b := by
    intro f hf e he
    have crit : f∈I.critical := by simpa only [C.critical_eq] using hf
    simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact code_cell I b fit _ ⟨hi,crit⟩
  exact flat_bits_sim codeSize (addressWidth I) (factor I b) base (fun f => literal (codes f))
    (fun f => literalBits codeSize (addressWidth I) (codes f)) C.critical
    (fun f hf => literal_bits_sim _ _ _ (by omega) _ (cells f hf))
    (fun f hf e he => cells f hf e (by simpa only [literal_bits_value] using he))

end PrepareBit
end Ohlc
