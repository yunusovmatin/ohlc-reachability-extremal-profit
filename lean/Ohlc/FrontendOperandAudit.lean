import Ohlc.FrontendTyped

set_option autoImplicit false
namespace Ohlc
namespace Frontend
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem finite_decode_width {q : Nat} (positive : 1≤q) (w : Wire q) :
    intWidth (finiteDecode w)≤q+3 := by
  have h:=wire_width positive w
  unfold finiteDecode
  cases eq : decodeWire w with
  | infinity => simp only [intWidth,Int.natAbs,natWidth,binary_depth_zero]; omega
  | finite z =>
    simp only [eq,wordWidth] at h
    change intWidth z≤q+3
    omega

theorem get_price_width {q : Nat} (positive : 1≤q) (H : Heap q) (large : 12<2^q) (ptr : Word q) :
    intWidth (getPrice H large ptr).value.1≤q+3 := by
  exact finite_decode_width positive _

theorem maximum_width (a z : Int) (q : Nat) (ha : intWidth a≤q+3) (hz : intWidth z≤q+3) :
    intWidth (max a z)≤q+3 := by
  by_cases le : a≤z
  · simpa only [Int.max_eq_right le] using hz
  · simpa only [Int.max_eq_left (by omega : z≤a)] using ha

theorem scan_maximum_width {q : Nat} (positive : 1≤q) (H : Heap q) (large : 12<2^q)
    (n : Nat) (ptr : Word q) (base : Int) (fits : intWidth base≤q+3) :
    intWidth (scanMaximum H large n ptr base).value≤q+3 := by
  induction n generalizing ptr with
  | zero => exact fits
  | succ n ih =>
    exact maximum_width _ _ q (get_price_width positive H large ptr) (ih _)

theorem signed_comparison_fee (q : Nat) (x y : Int) (hx : intWidth x≤q+3) (hy : intWidth y≤q+3) :
    school (intWidth x) (intWidth y)≤fee q := by
  have sum : intWidth x+intWidth y+1≤3*(q+3) := by omega
  have sq:=Nat.pow_le_pow_left sum 2
  have mul:=Nat.mul_le_mul_left 8 sq
  dsimp only [school,fee]
  simp only [Nat.mul_pow,Nat.reducePow,Nat.mul_assoc] at mul ⊢
  omega

/-- Logical trace of every comparison in the stored traversal. This predicate
    is not a runtime trace or an uncharged source of price values. -/
def ScanSafe {q : Nat} (H : Heap q) (large : 12<2^q) (base : Int) : Nat → Word q → Prop
  | 0,_ => intWidth base≤q+3
  | n+1,ptr =>
    intWidth (getPrice H large ptr).value.1≤q+3 ∧
    intWidth (scanMaximum H large n (getPrice H large ptr).value.2 base).value≤q+3 ∧
    school (intWidth (getPrice H large ptr).value.1)
      (intWidth (scanMaximum H large n (getPrice H large ptr).value.2 base).value)≤fee q ∧
    ScanSafe H large base n (getPrice H large ptr).value.2

theorem scan_all_operands {q : Nat} (positive : 1≤q) (H : Heap q) (large : 12<2^q)
    (base : Int) (fits : intWidth base≤q+3) (n : Nat) (ptr : Word q) :
    ScanSafe H large base n ptr := by
  induction n generalizing ptr with
  | zero => exact fits
  | succ n ih =>
    have h:=get_price_width positive H large ptr
    have t:=scan_maximum_width positive H large n (getPrice H large ptr).value.2 base fits
    exact ⟨h,t,signed_comparison_fee q _ _ h t,ih _⟩

theorem observed_scan_operands (I : Instance) (b : Nat) (fit : InputFits I b) :
    ScanSafe (observeInput I b fit).heap (global_large I b) I.first.H (4*N I)
      (observeInput I b fit).value.1 := by
  have bw:=global_width_covers_price I b
  have h:=fit.2.2 I.first.H (observed_high_mem (b:=I.first) (bars:=I.bars) List.mem_cons_self)
  exact scan_all_operands (global_width_positive I b) _ _ _ (by omega) _ _

theorem observed_scan_counter_width (I : Instance) (b : Nat) (fit : InputFits I b)
    (n : Nat) (hn : n≤4*N I) : natWidth n≤globalWidth I b := by
  have cap:=observed_input_capacity I b fit
  rw [observed_input_next] at cap
  exact nat_width_of_magnitude n (globalWidth I b) (global_width_positive I b) (by omega)

theorem price_allocation_fresh {q : Nat} (H : Heap q) (large : 12<2^q) (z : Int)
    (fits : Fits q (.finite z)) (tail : Word q) (room : H.next+1<2^q)
    (old : Word q) (live : old.val<H.next) : old≠(putPrice H large z fits tail room).value := by
  dsimp only [putPrice]
  exact allocate_fresh H ⟨7,by omega⟩ 3 (by omega) room _ old live

/-- Final partial-stage root, including the intermediate comparison and
    recursion-counter safety needed to justify this stage's declared fees. -/
theorem audited_input_root (I : Instance) (b : Nat) (fit : InputFits I b) :
    PricesRep (observeInput I b fit).heap (global_large I b) (observeInput I b fit).value.1
      (observedPrices I.bars) ∧
    (observeInput I b fit).value.2=I.globalHigh ∧
    (observeInput I b fit).heap.next=1+4*N I ∧
    (observeInput I b fit).heap.allocatedWords=20*N I ∧
    (observeInput I b fit).bitOperations≤3600000000*(N I+1)*(combinedWidth I b)^2 ∧
    (observeInput I b fit).heap.next<2^(globalWidth I b) ∧
    ScanSafe (observeInput I b fit).heap (global_large I b) I.first.H (4*N I)
      (observeInput I b fit).value.1 ∧
    (∀n,n≤4*N I → natWidth n≤globalWidth I b) :=
  ⟨observed_input_rep I b fit,observed_input_high I b fit,observed_input_next I b fit,
    observed_input_words I b fit,observed_input_bit_bound I b fit,observed_input_capacity I b fit,
    observed_scan_operands I b fit,fun n hn=>observed_scan_counter_width I b fit n hn⟩

end Frontend
end Ohlc
