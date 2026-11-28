import Ohlc.CandidateLayout
set_option autoImplicit false
namespace Ohlc
namespace CandidateArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration

def planBits (q : Nat) (a : Layout) (j : Nat) : BitWork Plan :=
  let top:=ltBits q j a.block
  if top.value then
    let ik:=splitBits q j a.candle
    let src:=ltBits q ik.value.2 a.source
    if src.value then
      let lt:=splitBits q ik.value.2 a.inner
      let zero:=eqBits q lt.value.2 0
      if zero.value then
        ⟨⟨0,ik.value.1,lt.value.1,0,false⟩,top.bitOperations+ik.bitOperations+src.bitOperations+lt.bitOperations+zero.bitOperations+20*fee q⟩
      else
        let prev:=calcBits q .sub lt.value.2 1
        let fp:=splitBits q prev.value 2
        let even:=eqBits q fp.value.2 0
        ⟨⟨if even.value then 1 else 2,ik.value.1,lt.value.1,fp.value.1,false⟩,
          top.bitOperations+ik.bitOperations+src.bitOperations+lt.bitOperations+zero.bitOperations+prev.bitOperations+fp.bitOperations+even.bitOperations+20*fee q⟩
    else
      let offset:=calcBits q .sub ik.value.2 a.source
      let rep:=ltBits q offset.value a.repeatWidth
      if rep.value then
        let fp:=splitBits q offset.value 6
        ⟨repeatPlan ik.value.1 fp.value.1 fp.value.2,
          top.bitOperations+ik.bitOperations+src.bitOperations+offset.bitOperations+rep.bitOperations+fp.bitOperations+40*fee q⟩
      else ⟨⟨5,ik.value.1,0,0,false⟩,top.bitOperations+ik.bitOperations+src.bitOperations+offset.bitOperations+rep.bitOperations+20*fee q⟩
  else
    let offset:=calcBits q .sub j a.block
    let mark:=ltBits q offset.value a.lives
    ⟨if mark.value then ⟨7,0,offset.value,0,false⟩ else ⟨8,0,0,0,false⟩,
      top.bitOperations+offset.bitOperations+mark.bitOperations+20*fee q⟩

theorem plan_bits_value (q : Nat) (a : Layout) (j : Nat) : (planBits q a j).value=plan a j := by
  simp only [planBits,ltBits,eqBits,splitBits,calcBits,calcValue,decide_eq_true_eq,plan]
  split
  · split
    · split
      · rfl
      · split <;> rfl
    · split <;> rfl
  · split <;> rfl

theorem plan_bits_cost {q : Nat} (large : 12<2^q) (a : Layout) (small : LayoutSmall q a) (j : Nat)
    (js : j<2^q) : (planBits q a j).bitOperations≤100*fee q := by
  have k : j%a.candle<2^q := Nat.lt_of_le_of_lt (Nat.mod_le _ _) js
  have t : j%a.candle%a.inner<2^q := Nat.lt_of_le_of_lt (Nat.mod_le _ _) k
  have prev : j%a.candle%a.inner-1<2^q := by omega
  have offset : j%a.candle-a.source<2^q := by omega
  have last : j-a.block<2^q := by omega
  have ps : (j%a.candle%a.inner-1)%2<2^q := Nat.lt_of_le_of_lt (Nat.mod_le _ _) prev
  have b0:=lt_bits_cost large j a.block js small.2.2.2.2.2.1
  have d0:=split_bits_cost large j a.candle js small.2.2.2.2.1
  have b1:=lt_bits_cost large (j%a.candle) a.source k small.2.2.2.1
  have d1:=split_bits_cost large (j%a.candle) a.inner k small.2.2.1
  have z:=eq_bits_cost large (j%a.candle%a.inner) 0 t (by omega)
  have sub:=calc_bits_cost large .sub (j%a.candle%a.inner) 1 t (by omega)
  have d2:=split_bits_cost large (j%a.candle%a.inner-1) 2 prev (by omega)
  have parity:=eq_bits_cost large ((j%a.candle%a.inner-1)%2) 0 ps (by omega)
  have rsub:=calc_bits_cost large .sub (j%a.candle) a.source k small.2.2.2.1
  have rep:=lt_bits_cost large (j%a.candle-a.source) a.repeatWidth offset small.2.2.2.2.2.2.2.2
  have rd:=split_bits_cost large (j%a.candle-a.source) 6 offset (by omega)
  have msub:=calc_bits_cost large .sub j a.block js small.2.2.2.2.2.1
  have mark:=lt_bits_cost large (j-a.block) a.lives last small.2.2.2.2.2.2.2.1
  dsimp only [planBits,ltBits,eqBits,splitBits,calcBits,calcValue] at b0 d0 b1 d1 z sub d2 parity rsub rep rd msub mark ⊢
  split
  · split
    · split <;> dsimp only <;> omega
    · split <;> dsimp only <;> omega
  · dsimp only; omega

/-- Eagerly read both bounded live and peak fields, even for plans whose final
    constructor does not need both. All those reads are included in the counter. -/
def storedOrdinal {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (r : Nat)
    (a : Layout) (c : Component) (j : Nat) : BitWork Code :=
  let p:=planBits q a j
  let l:=storedLive H large r ptr p.value.liveSlot
  let f:=priceAt H large r ptr p.value.peakSlot
  ⟨codeFromPlan p.value l.value f.value c,p.bitOperations+l.bitOperations+f.bitOperations+20*fee q⟩

theorem stored_ordinal_value {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (xs : List Int)
    (rep : PricesRep H large ptr xs) (n : Nat) (c : Component) (j : Nat) :
    (storedOrdinal H large ptr xs.length (layout n xs.length c) c j).value=ordinal n xs c j := by
  dsimp only [storedOrdinal]
  rw [plan_bits_value,stored_live_value H large xs ptr rep,price_at_value H large xs ptr rep]
  exact plan_ordinal_value n xs c j

theorem stored_ordinal_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (r : Nat)
    (a : Layout) (small : LayoutSmall q a) (c : Component) (j : Nat) (js : j<2^q) :
    (storedOrdinal H large ptr r a c j).bitOperations≤(30*r+134)*fee q := by
  have p:=plan_bits_cost large a small j js
  have l:=stored_live_cost H large r ptr (planBits q a j).value.liveSlot
  have f:=price_at_cost H large r ptr (planBits q a j).value.peakSlot
  dsimp only [storedOrdinal]
  simp only [Nat.add_mul,Nat.mul_assoc] at l f ⊢; omega

end CandidateArena
end Ohlc
