import Ohlc.CandidateScalar
set_option autoImplicit false
namespace Ohlc
namespace CandidateArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration

def LayoutSmall (q : Nat) (a : Layout) : Prop :=
  a.count<2^q ∧ a.critical<2^q ∧ a.inner<2^q ∧ a.source<2^q ∧ a.candle<2^q ∧
    a.block<2^q ∧ a.total<2^q ∧ a.lives<2^q ∧ a.repeatWidth<2^q

theorem layout_envelope (n r : Nat) (c : Component) (positive : 0<n) :
    n≤totalSize n r c ∧ r≤totalSize n r c ∧ innerSize r≤totalSize n r c ∧
    sourceSize r≤totalSize n r c ∧ candleSize r≤totalSize n r c ∧
    n*candleSize r≤totalSize n r c ∧ r+1≤totalSize n r c ∧ 6*r≤totalSize n r c := by
  have ip : 1≤innerSize r := by dsimp only [innerSize]; omega
  have il:=Nat.mul_le_mul_right (innerSize r) (show 1≤r+1 by omega)
  have rl:=Nat.mul_le_mul_left (r+1) ip
  have cp : 1≤candleSize r := by dsimp only [candleSize]; omega
  have cl:=Nat.mul_le_mul_right (candleSize r) (show 1≤n by omega)
  have nl:=Nat.mul_le_mul_left n cp
  have sl : sourceSize r≤candleSize r := by dsimp only [candleSize]; omega
  have six : 6*r≤candleSize r := by dsimp only [candleSize]; omega
  have block : n*candleSize r≤totalSize n r c := by dsimp only [totalSize]; omega
  have lives : r+1≤totalSize n r c := by dsimp only [totalSize]; omega
  simp only [Nat.one_mul,Nat.mul_one] at il rl cl nl
  change innerSize r≤sourceSize r at il
  exact ⟨by omega,by omega,by omega,by omega,by omega,block,lives,by omega⟩

theorem layout_small {q : Nat} (n r : Nat) (c : Component) (positive : 0<n)
    (small : totalSize n r c<2^q) : LayoutSmall q (layout n r c) := by
  obtain ⟨a,b,d,e,f,g,h,i⟩:=layout_envelope n r c positive
  exact ⟨by dsimp [layout]; omega,by dsimp [layout]; omega,by dsimp [layout]; omega,
    by dsimp [layout]; omega,by dsimp [layout]; omega,by dsimp [layout]; omega,small,
    by dsimp [layout]; omega,by dsimp [layout]; omega⟩

theorem layout_bits_cost {q : Nat} (large : 12<2^q) (n r : Nat) (c : Component)
    (positive : 0<n) (small : totalSize n r c<2^q) :
    (layoutBits q n r c).bitOperations≤100*fee q := by
  have e:=layout_envelope n r c positive
  have nr : n<2^q := by omega
  have rr : r<2^q := by omega
  have r1 : r+1<2^q := by omega
  have twice : 2*r<2^q := by have h:=e.2.2.1; dsimp only [innerSize] at h; omega
  have inn : innerSize r<2^q := by omega
  have src : sourceSize r<2^q := by omega
  have six : 6*r<2^q := by omega
  have sub : sourceSize r+6*r<2^q := by have h:=e.2.2.2.2.1; dsimp only [candleSize] at h; omega
  have ca : candleSize r<2^q := by omega
  have block : n*candleSize r<2^q := by omega
  have marks : n*candleSize r+(r+1)<2^q := by dsimp only [totalSize] at small; omega
  have a:=calc_bits_cost large .add r 1 rr (by omega)
  have b:=calc_bits_cost large .mul 2 r (by omega) rr
  have d:=calc_bits_cost large .add 1 (2*r) (by omega) twice
  have f:=calc_bits_cost large .mul (r+1) (innerSize r) r1 inn
  have g:=calc_bits_cost large .mul 6 r (by omega) rr
  have h:=calc_bits_cost large .add (sourceSize r) (6*r) src six
  have i:=calc_bits_cost large .add (sourceSize r+6*r) 1 sub (by omega)
  have j:=calc_bits_cost large .mul n (candleSize r) nr ca
  have k:=calc_bits_cost large .add (n*candleSize r) (r+1) block r1
  have l:=calc_bits_cost large .add (n*candleSize r+(r+1)) (if mayPad c then 1 else 0) marks (by split <;> omega)
  dsimp only [layoutBits]
  dsimp only [calcBits,calcValue,innerSize,sourceSize,candleSize] at a b d f g h i j k l ⊢
  omega

end CandidateArena
end Ohlc
