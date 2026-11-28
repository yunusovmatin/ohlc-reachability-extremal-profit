import Milestone1.Products

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000
namespace Ohlc
namespace NumericalBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit

def insert {n : Nat} (q : Nat) (labels : Vector Nat n) (x : Fin n) :
    List (Fin n) → BitWork (List (Fin n))
  | [] => ⟨[x],3*cellFee q⟩
  | y::ys =>
    let test : BitWork Bool:=⟨decide (labels[x.val]≤labels[y.val]),
      school (natWidth labels[x.val]) (natWidth labels[y.val])+4*cellFee q⟩
    if test.value then ⟨x::y::ys,test.bitOperations+2*cellFee q⟩ else
      let rest:=insert q labels x ys
      ⟨y::rest.value,test.bitOperations+rest.bitOperations+2*cellFee q⟩

theorem insert_value {n : Nat} (q : Nat) (labels : Vector Nat n)
    (x : Fin n) (xs : List (Fin n)) :
    (insert q labels x xs).value=(insertWork labels x xs).value := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases le : labels[x.val]≤labels[y.val]
    · simp [insert,insertWork,le]
    · simp [insert,insertWork,le,ih]

theorem insert_bound {n : Nat} (q : Nat) (labels : Vector Nat n)
    (x : Fin n) (xs : List (Fin n)) (positive : 1≤q)
    (width : ∀i : Fin n,natWidth labels[i.val]≤q) :
    (insert q labels x xs).bitOperations≤8*(xs.length+1)*cellFee q := by
  induction xs with
  | nil => simp only [insert,List.length_nil,Nat.zero_add,Nat.mul_one]; omega
  | cons y ys ih =>
    have test:=school_linear_bound _ _ q positive (width x) (width y)
    have fee : school (natWidth labels[x.val]) (natWidth labels[y.val])≤cellFee q := by
      have sq:=Nat.pow_le_pow_left (Nat.le_succ q) 2
      simp only [Nat.succ_eq_add_one] at sq
      have scaled:=Nat.mul_le_mul_left 72 sq
      unfold cellFee
      omega
    dsimp only [insert]
    split <;> dsimp only <;> simp only [List.length_cons] <;> grind

def sort {n : Nat} (q : Nat) (labels : Vector Nat n) :
    List (Fin n) → BitWork (List (Fin n))
  | [] => ⟨[],cellFee q⟩
  | x::xs =>
    let tail:=sort q labels xs
    let result:=insert q labels x tail.value
    ⟨result.value,tail.bitOperations+result.bitOperations+2*cellFee q⟩

theorem sort_value {n : Nat} (q : Nat) (labels : Vector Nat n) (xs : List (Fin n)) :
    (sort q labels xs).value=(sortWork labels xs).value := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sort,sortWork,insert_value,ih]

theorem sort_length {n : Nat} (q : Nat) (labels : Vector Nat n) (xs : List (Fin n)) :
    (sort q labels xs).value.length=xs.length := by
  rw [sort_value,sort_work_value,Efficient.sort_length]

theorem sort_bound {n : Nat} (q : Nat) (labels : Vector Nat n)
    (xs : List (Fin n)) (positive : 1≤q) (width : ∀i : Fin n,natWidth labels[i.val]≤q) :
    (sort q labels xs).bitOperations≤20*(xs.length+1)^2*cellFee q := by
  induction xs with
  | nil => simp only [sort,List.length_nil]; grind
  | cons x xs ih =>
    have head:=insert_bound q labels x (sort q labels xs).value positive width
    rw [sort_length] at head
    dsimp only [sort]
    simp only [List.length_cons]
    grind

def column {n : Nat} (q : Nat) (A D : Dense n) (k i : Fin n)
    (xs : List (Fin n)) : BitWork Weight :=
  let dot:=dotBits D A i k xs
  let chosen:=chooseBits (if i=k then .finite 0 else .infinity) dot.value
  ⟨chosen.value,dot.bitOperations+chosen.bitOperations+2*cellFee q⟩

theorem column_value {n : Nat} (q : Nat) (A D : Dense n) (k i : Fin n)
    (xs : List (Fin n)) :
    (column q A D k i xs).value=(columnWork A D k i xs).value := by
  simp only [column,columnWork,dot_bits_value,chooseBits,chooseWork]

theorem column_width {n m r : Nat} (q : Nat) (A D : Dense n)
    (ha : MatrixBound m A) (hd : MatrixBound r D) (data : natWidth (r+m)+2≤q)
    (k i : Fin n) : wordWidth (column q A D k i (indices q n).value).value≤q := by
  rw [column_value,indices_value,←fin_work_value n]
  exact Nat.le_trans (word_from_bound (column_bounded A D ha hd k i)) data

theorem column_bound {n m r : Nat} (q : Nat) (A D : Dense n)
    (ha : MatrixBound m A) (hd : MatrixBound r D) (data : natWidth (r+m)+2≤q)
    (address : natWidth n+1≤q) (k i : Fin n) :
    (column q A D k i (indices q n).value).bitOperations≤1500*(n+1)*(q+1)^2 := by
  have positive : 1≤q:=by have h:=nat_width_positive (r+m); omega
  have dot:=dot_bits_bound D A hd ha data address i k (indices q n).value
  rw [indices_length] at dot
  have a : wordWidth (if i=k then .finite 0 else .infinity)≤q := by
    split
    · have h:=int_width_of_magnitude 0 1 (by decide) (by decide)
      have p:=nat_width_positive (r+m)
      change 1+intWidth 0≤q
      omega
    · exact positive
  have b : wordWidth (dotBits D A i k (indices q n).value).value≤q := by
    have h:=dot_operands_bounded D A hd ha i k (indices q n).value
    rw [←dot_bits_value] at h
    exact Nat.le_trans (word_from_bound h) data
  have choice:=school_linear_bound _ _ q positive a b
  change _+school _ _+2*cellFee q≤_
  unfold cellFee
  grind

theorem fill_accounting (n q c d : Nat)
    (hc : c≤n*(1500*(n+1)*(q+1)^2)+(7*n+7)*cellFee q)
    (hd : d≤n*(n*(256*(q+1)^2))+(7*n*n+15*n+8)*cellFee q) :
    (n+1)*cellFee q+c+d+2*cellFee q≤20000*(n+1)^2*(q+1)^2 := by
  unfold cellFee at *
  generalize hs : (q+1)^2=S at *
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  try simp only [Nat.mul_left_comm n 128,Nat.mul_left_comm n 1500,Nat.mul_left_comm n 256,
    Nat.mul_left_comm n 7,Nat.mul_left_comm n 15,Nat.mul_comm n 128,Nat.mul_comm n 1500,
    Nat.mul_comm n 256,Nat.reduceMul,Nat.reduceAdd] at *
  omega

theorem process_accounting (n q l c d : Nat)
    (hc : c≤20000*(n+1)^2*(q+1)^2)
    (hd : d≤25000*(l+1)*(n+1)^2*(q+1)^2) :
    c+d+cellFee q≤25000*(l+2)*(n+1)^2*(q+1)^2 := by
  unfold cellFee at *
  generalize hs : (q+1)^2=S at *
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  try simp only [Nat.mul_left_comm n 128,Nat.mul_left_comm n 1500,Nat.mul_left_comm n 256,
    Nat.mul_left_comm n 7,Nat.mul_left_comm n 15,Nat.mul_comm n 128,Nat.mul_comm n 1500,
    Nat.mul_comm n 256,Nat.reduceMul,Nat.reduceAdd] at *
  omega

theorem process_empty_accounting (n q : Nat) :
    cellFee q≤25000*(0+1)*(n+1)^2*(q+1)^2 := by
  unfold cellFee at *
  generalize hs : (q+1)^2=S at *
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  try simp only [Nat.mul_left_comm n 128,Nat.mul_left_comm n 1500,Nat.mul_left_comm n 256,
    Nat.mul_left_comm n 7,Nat.mul_left_comm n 15,Nat.mul_comm n 128,Nat.mul_comm n 1500,
    Nat.mul_comm n 256,Nat.reduceMul,Nat.reduceAdd] at *
  omega

theorem closure_accounting (n q c d e : Nat)
    (hc : c≤20*(n+1)^2*cellFee q)
    (hd : d≤5000*(n+1)^2*(q+1)^2)
    (he : e≤25000*(n+1)*(n+1)^2*(q+1)^2) :
    (n+1)*cellFee q+c+d+e+2*cellFee q≤50000*(n+1)^3*(q+1)^2 := by
  unfold cellFee at *
  generalize hs : (q+1)^2=S at *
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  try simp only [Nat.mul_left_comm n 128,Nat.mul_left_comm n 1500,Nat.mul_left_comm n 256,
    Nat.mul_left_comm n 7,Nat.mul_left_comm n 15,Nat.mul_comm n 128,Nat.mul_comm n 1500,
    Nat.mul_comm n 256,Nat.reduceMul,Nat.reduceAdd] at *
  omega

def fill {n : Nat} (q : Nat) (A D : Dense n) (k : Fin n) : BitWork (Dense n) :=
  let xs:=indices q n
  let col:=row q (fun i=>column q A D k i xs.value) xs.value (indices_value q n)
  let result:=matrix q (fun i j=>if j=k then ⟨col.value[i],2*cellFee q⟩ else read q D i j)
  ⟨result.value,xs.bitOperations+col.bitOperations+result.bitOperations+2*cellFee q⟩

theorem fill_value {n : Nat} (q : Nat) (A D : Dense n) (k : Fin n) :
    (fill q A D k).value=(fillWork A D k).value := by
  simp only [fill,fillWork,matrix_value,matrix_work_value,row_value,row_work_value]
  congr 1
  funext i j
  split
  · simp only [Vector.getElem_ofFn,column_value,indices_value,fin_work_value]
  · rfl

theorem fill_bound {n m r : Nat} (q : Nat) (A D : Dense n)
    (ha : MatrixBound m A) (hd : MatrixBound r D) (data : natWidth (r+m)+2≤q)
    (address : natWidth n+1≤q) (k : Fin n) :
    (fill q A D k).bitOperations≤20000*(n+1)^2*(q+1)^2 := by
  have col:=row_bound q (1500*(n+1)*(q+1)^2)
    (fun i=>column q A D k i (indices q n).value) _ (indices_value q n)
    (column_bound q A D ha hd data address k) (column_width q A D ha hd data k)
  have dataD : natWidth r+2≤q:=by
    have h:=nat_width_mono (show r≤r+m by omega); omega
  have callback : ∀i j : Fin n,
      (if j=k then (⟨(row q (fun i=>column q A D k i (indices q n).value)
        (indices q n).value (indices_value q n)).value[i],2*cellFee q⟩ : BitWork Weight)
       else read q D i j).bitOperations≤256*(q+1)^2 := by
    intro i j
    split
    · simp only; unfold cellFee; omega
    · exact read_bound q D hd dataD address i j
  have copiedWidth : ∀i j : Fin n,
      wordWidth (if j=k then (⟨(row q (fun i=>column q A D k i (indices q n).value)
        (indices q n).value (indices_value q n)).value[i],2*cellFee q⟩ : BitWork Weight)
       else read q D i j).value≤q := by
    intro i j
    split
    · simpa [row_value] using column_width q A D ha hd data k i
    · exact Nat.le_trans (word_from_bound (hd i j)) dataD
  have copied:=matrix_bound q (256*(q+1)^2) _ callback copiedWidth
  change (n+1)*cellFee q+_+_+2*cellFee q≤_
  exact fill_accounting n q _ _ col copied

def process {n : Nat} (q : Nat) (A : Dense n) :
    List (Fin n) → Dense n → BitWork (Dense n)
  | [],D => ⟨D,cellFee q⟩
  | k::ks,D =>
    let next:=fill q A D k
    let tail:=process q A ks next.value
    ⟨tail.value,next.bitOperations+tail.bitOperations+cellFee q⟩

theorem process_value {n : Nat} (q : Nat) (A : Dense n)
    (xs : List (Fin n)) (D : Dense n) :
    (process q A xs D).value=(processWork A xs D).value := by
  induction xs generalizing D with
  | nil => rfl
  | cons k ks ih => simp only [process,processWork,ih,fill_value]

theorem process_bound {n m r : Nat} (q : Nat) (A D : Dense n)
    (ha : MatrixBound m A) (hd : MatrixBound r D) (xs : List (Fin n))
    (data : natWidth (r+(xs.length+1)*m)+2≤q) (address : natWidth n+1≤q) :
    (process q A xs D).bitOperations≤25000*(xs.length+1)*(n+1)^2*(q+1)^2 := by
  induction xs generalizing r D with
  | nil =>
    simpa only [List.length_nil] using process_empty_accounting n q
  | cons k ks ih =>
    have firstData : natWidth (r+m)+2≤q := by
      have h:=nat_width_mono (show r+m≤r+((k::ks).length+1)*m by
        simp only [List.length_cons]; grind)
      omega
    have first:=fill_bound q A D ha hd firstData address k
    have next:=fill_bounded A D ha hd k
    rw [←fill_value q A D k] at next
    have laterData : natWidth (r+m+(ks.length+1)*m)+2≤q := by
      have eq : r+m+(ks.length+1)*m=r+((k::ks).length+1)*m:=by
        simp only [List.length_cons]; grind
      rw [eq]; exact data
    have tail:=ih (fill q A D k).value next laterData
    change _+_+cellFee q≤_
    simpa only [List.length_cons,Nat.add_assoc] using process_accounting n q ks.length _ _ first tail

def closure {n : Nat} (q : Nat) (A : Dense n) (labels : Vector Nat n) : BitWork (Dense n) :=
  let xs:=indices q n
  let ordered:=sort q labels xs.value
  let init:=empty q n
  let body:=process q A ordered.value init.value
  ⟨body.value,xs.bitOperations+ordered.bitOperations+init.bitOperations+body.bitOperations+2*cellFee q⟩

theorem closure_value {n : Nat} (q : Nat) (A : Dense n) (labels : Vector Nat n) :
    (closure q A labels).value=(closureWork A labels).value := by
  simp only [closure,closureWork,process_value,sort_value,empty_value,indices_value,fin_work_value]

theorem closure_bound {n m : Nat} (q : Nat) (A : Dense n) (labels : Vector Nat n)
    (ha : MatrixBound m A) (data : natWidth ((n+1)*m)+2≤q)
    (address : natWidth n+1≤q) (rankWidth : ∀i : Fin n,natWidth labels[i.val]≤q) :
    (closure q A labels).bitOperations≤50000*(n+1)^3*(q+1)^2 := by
  have positive : 1≤q:=by have h:=nat_width_positive ((n+1)*m); omega
  have ordering:=sort_bound q labels (indices q n).value positive rankWidth
  rw [indices_length] at ordering
  have init:=empty_bound q n positive
  have len : (sort q labels (indices q n).value).value.length=n:=by
    rw [sort_length,indices_length]
  have body:=process_bound q A (empty q n).value ha
    (by rw [empty_value]; exact empty_bounded n 0)
    (sort q labels (indices q n).value).value
    (by rw [len,Nat.zero_add]; exact data) address
  rw [len] at body
  change (n+1)*cellFee q+_+_+_+2*cellFee q≤_
  exact closure_accounting n q _ _ _ ordering init body

end NumericalBit
end Ohlc
