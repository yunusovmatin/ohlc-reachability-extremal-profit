import Ohlc.CandidateSequence
set_option autoImplicit false
namespace Ohlc
namespace CandidateArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration

def liveAt (xs : List Int) (j : Nat) : Live :=
  if j=0 then .waiting else .active ((xs[j-1]?).getD 0)

def firstAt (xs : List Int) (i : Nat) (l : Live) (j : Nat) : Code :=
  if j=0 then .noStop i l else
    let f:=(xs[(j-1)/2]?).getD 0
    if (j-1)%2=0 then .firstLoss i l f else .firstDisable i l f

def six (i : Nat) (f : Int) : Nat → Code
  | 0=>.repeatLoss i false f | 1=>.repeatLoss i true f
  | 2=>.repeatDisable i false f | 3=>.repeatDisable i true f
  | 4=>.finishActive i false f | _=>.finishActive i true f

def sourceAt (xs : List Int) (i j : Nat) : Code :=
  firstAt xs i (liveAt xs (j/innerSize xs.length)) (j%innerSize xs.length)

def repeatAt (xs : List Int) (i j : Nat) : Code := six i ((xs[j/6]?).getD 0) (j%6)

def candleAt (xs : List Int) (i j : Nat) : Code :=
  if j<sourceSize xs.length then sourceAt xs i j else
  if j-sourceSize xs.length<6*xs.length then repeatAt xs i (j-sourceSize xs.length) else .finishWaiting i

def ordinal (n : Nat) (xs : List Int) (c : Component) (j : Nat) : Code :=
  if j<n*candleSize xs.length then candleAt xs (j/candleSize xs.length) (j%candleSize xs.length) else
  if j-n*candleSize xs.length<xs.length+1 then .marking (liveAt xs (j-n*candleSize xs.length)) else .padding c.terminal

theorem flat_get_index {α β : Type} (xs : List α) (F : α→List β) (k : Nat)
    (sizes : ∀x∈xs,(F x).length=k) (positive : 0<k) (j : Nat) (bound : j<xs.length*k) :
    (xs.flatMap F)[j]?=(xs[j/k]?.bind (fun x=>(F x)[j%k]?)) := by
  have a:=(Nat.div_lt_iff_lt_mul positive).mpr bound
  have h:=flat_get_block xs F k sizes (j/k) (j%k) a (Nat.mod_lt _ positive)
  have eq : j/k*k+j%k=j := by simpa only [Nat.mul_comm] using Nat.div_add_mod j k
  rw [eq] at h; exact h

theorem live_at_get (xs : List Int) (j : Nat) (bound : j<xs.length+1) : (lives xs)[j]?=some (liveAt xs j) := by
  cases j with
  | zero=>rfl
  | succ j=>
    have small : j<xs.length := by omega
    simp only [lives,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_eq_getElem small,Option.map_some]
    simp [liveAt,List.getElem?_eq_getElem small]

theorem first_at_get (xs : List Int) (i : Nat) (l : Live) (j : Nat) (bound : j<innerSize xs.length) :
    (firsts xs i l)[j]?=some (firstAt xs i l j) := by
  cases j with
  | zero=>rfl
  | succ j=>
    have small : j<xs.length*2 := by dsimp only [innerSize] at bound; omega
    have flat:=flat_get_index xs (fun f=>[Code.firstLoss i l f,.firstDisable i l f]) 2
      (by intro f hf; rfl) (by decide) j small
    have ix : j/2<xs.length := (Nat.div_lt_iff_lt_mul (by decide)).mpr small
    have parity:=Nat.mod_lt j (by decide : 0<2)
    simp only [firsts,List.getElem?_cons_succ,flat,List.getElem?_eq_getElem ix,Option.bind_some]
    have cases : j%2=0 ∨ j%2=1 := by omega
    rcases cases with zero|one
    · simp [firstAt,zero,List.getElem?_eq_getElem ix]
    · simp [firstAt,one,List.getElem?_eq_getElem ix]

theorem source_at_get (xs : List Int) (i j : Nat) (bound : j<sourceSize xs.length) :
    (sources xs i)[j]?=some (sourceAt xs i j) := by
  have pos : 0<innerSize xs.length := by dsimp only [innerSize]; omega
  have size : (lives xs).length=xs.length+1 := by simp [lives]
  have b : j<(lives xs).length*innerSize xs.length := by simpa only [size,sourceSize] using bound
  have flat:=flat_get_index (lives xs) (firsts xs i) (innerSize xs.length) (fun l _=>firsts_length xs i l) pos j b
  have ix : j/innerSize xs.length<xs.length+1 := by rw [←size]; exact (Nat.div_lt_iff_lt_mul pos).mpr b
  dsimp only [sources,sourceAt]
  rw [flat,live_at_get xs _ ix,Option.bind_some]
  exact first_at_get xs i _ _ (Nat.mod_lt _ pos)

theorem six_get (i : Nat) (f : Int) (j : Nat) (bound : j<6) :
    ([Code.repeatLoss i false f,.repeatLoss i true f,.repeatDisable i false f,.repeatDisable i true f,.finishActive i false f,.finishActive i true f])[j]?=some (six i f j) := by
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases cases with eq|eq|eq|eq|eq|eq <;> subst j <;> rfl

theorem repeat_at_get (xs : List Int) (i j : Nat) (bound : j<6*xs.length) :
    (repeats xs i)[j]?=some (repeatAt xs i j) := by
  have small : j<xs.length*6 := by omega
  have flat:=flat_get_index xs (fun f=>[Code.repeatLoss i false f,.repeatLoss i true f,.repeatDisable i false f,.repeatDisable i true f,.finishActive i false f,.finishActive i true f]) 6
    (by intro f hf; rfl) (by decide) j small
  have ix : j/6<xs.length := (Nat.div_lt_iff_lt_mul (by decide)).mpr small
  dsimp only [repeats,repeatAt]
  rw [flat,List.getElem?_eq_getElem ix,Option.bind_some,six_get i _ _ (Nat.mod_lt _ (by decide))]
  simp

theorem candle_at_get (xs : List Int) (i j : Nat) (bound : j<candleSize xs.length) :
    (candle xs i)[j]?=some (candleAt xs i j) := by
  dsimp only [candle,candleAt]
  by_cases src : j<sourceSize xs.length
  · rw [if_pos src,List.getElem?_append_left (by rw [sources_length]; exact src)]
    exact source_at_get xs i j src
  · rw [if_neg src,List.getElem?_append_right (by rw [sources_length]; omega),sources_length]
    by_cases rep : j-sourceSize xs.length<6*xs.length
    · rw [if_pos rep,List.getElem?_append_left (by rw [repeats_length]; exact rep)]
      exact repeat_at_get xs i _ rep
    · rw [if_neg rep,List.getElem?_append_right (by rw [repeats_length]; omega),repeats_length]
      have eq : j-sourceSize xs.length-6*xs.length=0 := by dsimp only [candleSize] at bound; omega
      rw [eq]; rfl

theorem ordinal_get (n : Nat) (xs : List Int) (c : Component) (j : Nat) (bound : j<totalSize n xs.length c) :
    (sequence n xs c)[j]?=some (ordinal n xs c j) := by
  have pos : 0<candleSize xs.length := by dsimp only [candleSize]; omega
  have len : ((List.range n).flatMap (candle xs)).length=n*candleSize xs.length := by
    have h:=Weighted.flat_length (List.range n) (candle xs) (candleSize xs.length) (fun i _=>candle_length xs i)
    simpa using h
  dsimp only [sequence,ordinal]
  rw [List.append_assoc]
  by_cases cand : j<n*candleSize xs.length
  · rw [if_pos cand,List.getElem?_append_left (by rw [len]; exact cand)]
    have flat:=flat_get_index (List.range n) (candle xs) (candleSize xs.length)
      (fun i _=>candle_length xs i) pos j (by simpa using cand)
    have ix : j/candleSize xs.length<n := (Nat.div_lt_iff_lt_mul pos).mpr cand
    rw [flat,List.getElem?_range ix,Option.bind_some]
    exact candle_at_get xs _ _ (Nat.mod_lt _ pos)
  · rw [if_neg cand,List.getElem?_append_right (by rw [len]; omega),len]
    by_cases mark : j-n*candleSize xs.length<xs.length+1
    · rw [if_pos mark,List.getElem?_append_left (by simp [lives]; exact mark),List.getElem?_map,live_at_get xs _ mark]
      rfl
    · rw [if_neg mark,List.getElem?_append_right (by simp [lives]; omega)]
      have pad : mayPad c=true := by
        by_cases yes : mayPad c=true
        · exact yes
        · have b : j<n*candleSize xs.length+(xs.length+1) := by
            simpa only [totalSize,if_neg yes,Nat.add_zero] using bound
          omega
      rw [if_pos pad]
      have eq : j-n*candleSize xs.length-((lives xs).map Code.marking).length=0 := by
        simp only [lives,List.length_map,List.length_cons]
        dsimp only [totalSize] at bound
        rw [if_pos pad] at bound
        omega
      rw [eq]; rfl

end CandidateArena
end Ohlc
