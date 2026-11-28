import Ohlc.PreparationCached

set_option autoImplicit false
namespace Ohlc
namespace Preparation
open Weighted

def lengthWork {α : Type} : List α → Work Nat
  | [] => ⟨0,1⟩
  | _::xs => let tail := lengthWork xs; ⟨tail.value+1,tail.charge+2⟩
theorem length_value {α : Type} (xs : List α) : (lengthWork xs).value=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lengthWork,ih]
theorem length_charge {α : Type} (xs : List α) : (lengthWork xs).charge=2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [lengthWork,List.length_cons,ih]; omega

def highWork (base : Int) : List Candle → Work Int
  | [] => ⟨base,1⟩
  | b::bs => let tail := highWork base bs; ⟨max b.H tail.value,tail.charge+3⟩
theorem high_value (base : Int) (bs : List Candle) : (highWork base bs).value=maxHigh base bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [highWork,maxHigh,ih]
theorem high_charge (base : Int) (bs : List Candle) : (highWork base bs).charge=3*bs.length+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [highWork,List.length_cons,ih]; omega

def observedWork : List Candle → Work (List Int)
  | [] => ⟨[],1⟩
  | b::bs => let tail := observedWork bs; ⟨b.O::b.H::b.L::b.C::tail.value,tail.charge+6⟩
theorem observed_value (bs : List Candle) : (observedWork bs).value=observedPrices bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [observedWork,observedPrices,ih]
theorem observed_charge (bs : List Candle) : (observedWork bs).charge=6*bs.length+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [observedWork,List.length_cons,ih]; omega

def profiles (d : Int) : List Int → Work (List Int)
  | [] => ⟨[],1⟩
  | p::ps => let tail := profiles d ps
             ⟨(p-1)::p::(p+1)::(p+d-1)::(p+d)::(p+d+1)::tail.value,tail.charge+16⟩
theorem profiles_value (d : Int) (ps : List Int) :
    (profiles d ps).value=ps.flatMap (fun p => [p-1,p,p+1,p+d-1,p+d,p+d+1]) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [profiles,ih]
theorem profiles_charge (d : Int) (ps : List Int) : (profiles d ps).charge=16*ps.length+1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [profiles,List.length_cons,ih]; omega

def rawWork (E d : Int) (ps : List Int) : Work (List Int) :=
  let tail := profiles d ps
  ⟨E::(E+d-1)::(E+d)::tail.value,tail.charge+8⟩
theorem raw_value (E d : Int) (ps : List Int) : (rawWork E d ps).value=rawCritical ps E d := by
  simp [rawWork,rawCritical,profiles_value]
theorem raw_charge (E d : Int) (ps : List Int) : (rawWork E d ps).charge=16*ps.length+9 := by
  simp only [rawWork,profiles_charge]

def clipped (E G : Int) : List Int → Work (List Int)
  | [] => ⟨[],1⟩
  | x::xs => let tail := clipped E G xs
             ⟨if E≤x ∧ x≤G then x::tail.value else tail.value,tail.charge+8⟩
theorem clipped_value (E G : Int) (xs : List Int) :
    (clipped E G xs).value=xs.filter (fun x => decide (E≤x ∧ x≤G)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : E≤x ∧ x≤G <;> simp [clipped,ih,h]
theorem clipped_charge (E G : Int) (xs : List Int) : (clipped E G xs).charge=8*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [clipped,List.length_cons,ih]; omega

def criticalWork (I : Instance) : Work (List Int) :=
  let prices := observedWork I.bars
  let high := highWork I.first.H I.rest
  let raw := rawWork I.params.E I.params.d prices.value
  let result := clipped I.params.E high.value raw.value
  ⟨result.value,prices.charge+high.charge+raw.charge+result.charge+4⟩

theorem critical_value (I : Instance) : (criticalWork I).value=I.critical := by
  simp only [criticalWork,clipped_value,raw_value,observed_value,high_value,Instance.critical,Instance.globalHigh,critical]

theorem critical_charge (I : Instance) : (criticalWork I).charge≤300*(N I+1) := by
  have prices := observed_prices_length I.bars
  have raw := raw_length (observedPrices I.bars) I.params.E I.params.d
  dsimp only [criticalWork]
  rw [observed_charge,high_charge,raw_charge,clipped_charge,raw_value,observed_value,raw]
  rw [prices]
  change 6*N I+1+(3*I.rest.length+1)+(16*(4*N I)+9)+
    (8*(3+6*(4*N I))+1)+4≤300*(N I+1)
  have len : N I=I.rest.length+1 := rfl
  omega

def buildCache (I : Instance) : Work (Cache I) :=
  let bs := I.bars
  let size := lengthWork bs
  let S := criticalWork I
  ⟨⟨bs,size.value,S.value,rfl,length_value bs,critical_value I⟩,size.charge+S.charge+4⟩

theorem cache_charge (I : Instance) : (buildCache I).charge≤400*(N I+1) := by
  have h := critical_charge I
  dsimp only [buildCache]
  rw [length_charge]
  change 2*N I+1+(criticalWork I).charge+4≤400*(N I+1)
  omega

end Preparation
end Ohlc
