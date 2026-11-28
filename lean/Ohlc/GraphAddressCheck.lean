import Ohlc.GraphScatterPrefix

set_option autoImplicit false
namespace Ohlc
namespace GraphBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit

def repeatBar : Candle := ⟨0,1,0,0,by decide,by decide⟩

def repeatedInstance (n : Nat) : Instance :=
  ⟨⟨1,1,1,by decide,by decide⟩,repeatBar,List.replicate n repeatBar,by decide⟩

theorem repeated_count (n : Nat) : N (repeatedInstance n)=n+1 := by
  simp only [N,Instance.bars,repeatedInstance,List.length_cons,List.length_replicate]

theorem repeated_high (n : Nat) : (repeatedInstance n).globalHigh=1 := by
  change maxHigh 1 (List.replicate n repeatBar)=1
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,maxHigh]; rw [ih]; decide

def unitProfile (p : Int) : List Int := [p-1,p,p+1,p+1-1,p+1,p+1+1]
def unitClip (x : Int) : Bool := decide ((1:Int)≤x ∧ x≤1)

theorem unit_profile_count (p : Int) (hp : p=0 ∨ p=1) :
    ((unitProfile p).filter unitClip).length=2 := by rcases hp with rfl | rfl <;> decide

theorem repeated_prices (n : Nat) (p : Int) (hp : p∈observedPrices (repeatedInstance n).bars) : p=0 ∨ p=1 := by
  obtain ⟨c,hc,hp⟩ := List.mem_flatMap.mp hp
  have eq : c=repeatBar := by
    change c∈repeatBar::List.replicate n repeatBar at hc
    rcases List.mem_cons.mp hc with eq | mem
    · exact eq
    · exact List.eq_of_mem_replicate mem
  rw [eq] at hp
  simp only [repeatBar,List.mem_cons,List.not_mem_nil,or_false] at hp
  omega

theorem repeated_critical_count (n : Nat) : (repeatedInstance n).critical.length=8*(n+1)+2 := by
  have prices := repeated_prices n
  have count := flat_length (observedPrices (repeatedInstance n).bars)
    (fun p => (unitProfile p).filter unitClip) 2 (fun p hp => unit_profile_count p (prices p hp))
  have headCount : ([1,1+1-1,1+1].filter unitClip).length=2 := by decide
  change ((rawCritical (observedPrices (repeatedInstance n).bars) 1 1).filter
    (fun x => decide ((1:Int)≤x ∧ x≤(repeatedInstance n).globalHigh))).length=8*(n+1)+2
  rw [repeated_high]
  change (([1,1+1-1,1+1]++(observedPrices (repeatedInstance n).bars).flatMap unitProfile).filter unitClip).length=8*(n+1)+2
  rw [List.filter_append,List.length_append,headCount,List.filter_flatMap]
  rw [count,observed_prices_length]
  have bars : (repeatedInstance n).bars.length=n+1 := repeated_count n
  rw [bars]
  omega

theorem repeated_raw_vertex_count (n : Nat) :
    (Weighted.vertexCandidates (repeatedInstance n)).length=(n+2)*(8*(n+1)+3)+2*(n+1)+3 := by
  rw [vertex_candidates_length,repeated_count,repeated_critical_count]

theorem repeated_16384_log : countLog (repeatedInstance 16383)=15 := by
  rw [countLog,repeated_count]
  change ceilLog2 16385=15
  have least := ceil_log2_characterisation 16385 (by decide)
  have upper := least.2 15 (by decide)
  have lower : 15≤ceilLog2 16385 := by
    by_cases small : 15≤ceilLog2 16385
    · exact small
    have sm : ceilLog2 16385≤14 := by omega
    have power := Nat.pow_le_pow_right (by decide : 0<2) sm
    have numeric : 2^14=16384 := by decide
    rw [numeric] at power
    omega
  omega

/-- The old local cursor word is not a flat address for the full raw list.
    This does not refute larger-word or segmented preparation layouts. -/
theorem old_cursor_not_flat_candidate_address :
    let I := repeatedInstance 16383
    let last := (Weighted.vertexCandidates I).length-1
    addressWidth I=31 ∧ (Weighted.vertexCandidates I).length=2147696646 ∧
    2^(addressWidth I)≤last ∧ addressWidth I<natWidth last := by
  dsimp only
  have address : addressWidth (repeatedInstance 16383)=31 := by rw [addressWidth,repeated_16384_log]
  have length : (Weighted.vertexCandidates (repeatedInstance 16383)).length=2147696646 := by
    rw [repeated_raw_vertex_count]
  rw [address,length]
  refine ⟨rfl,rfl,by decide,?_⟩
  have magnitude := nat_magnitude 2147696645
  by_cases small : 31<natWidth 2147696645
  · exact small
  have narrow : natWidth 2147696645≤31 := by omega
  have power := Nat.pow_le_pow_right (by decide : 0<2) narrow
  have numeric : 2^31=2147483648 := by decide
  rw [numeric] at power
  omega

end GraphBit
end Ohlc
