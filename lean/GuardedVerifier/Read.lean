import GuardedVerifier.Regression
set_option autoImplicit false
namespace Ohlc.GuardedVerifier
open Storage Bit Arena WitnessCertificate

/-- One fixed-width word transfer from the actual array. The index type
    contains the physical bound, independently of the supplied descriptor. -/
def arrayWord {w : Nat} (a : Array (Word w)) (i : Fin a.size) : BitWork (Word w) :=
  ⟨a[i.val],fee w⟩

def actualWordsWork {w : Nat} (a : Array (Word w)) : BitWork (List (Word w)) :=
  let indices := enumWork w a.size
  let read := mapWork w (arrayWord a) indices.value
  ⟨read.value,indices.bitOperations+read.bitOperations+8*fee w⟩

theorem actual_words_value {w : Nat} (a : Array (Word w)) :
    (actualWordsWork a).value=a.toList := by
  simp only [actualWordsWork,map_work_value,enum_work_value,arrayWord]
  apply List.ext_getElem
  · simp
  · intro i hl hr
    simp only [List.getElem_map,List.getElem_finRange,Array.getElem_toList ]
    rfl

theorem actual_words_cost {w : Nat} (a : Array (Word w)) :
    (actualWordsWork a).bitOperations≤(25*a.size+16)*fee w := by
  have body := map_work_cost w (arrayWord a) (enumWork w a.size).value 1
    (fun _ _ => by simp [arrayWord])
  rw [enum_work_value,List.length_finRange] at body
  change (12*a.size+4)*fee w+(mapWork w (arrayWord a) (enumWork w a.size).value).bitOperations+8*fee w≤_
  rw [enum_work_value]
  simp only [Nat.add_mul,Nat.mul_assoc] at body ⊢
  omega

/-- Only the fixed-size transport preflight runs on a rejected descriptor.
    The wider charge also covers comparison with the trusted size field. -/
def preflightFee {w : Nat} (x : External w) : Nat :=
  32*fee (w+natWidth x.words.size+4)

def readExternal {w : Nat} (x : External w) : BitWork (Option (List (Word w))) :=
  if BoundaryOK x then
    let out := actualWordsWork x.words
    ⟨some out.value,out.bitOperations+preflightFee x⟩
  else ⟨none,preflightFee x⟩

theorem read_external_bad {w : Nat} (x : External w) (bad : ¬ BoundaryOK x) :
    readExternal x=⟨none,preflightFee x⟩ := by simp only [readExternal,if_neg bad]

theorem read_external_good {w : Nat} (x : External w) (ok : BoundaryOK x) :
    (readExternal x).value=some x.words.toList := by
  simp only [readExternal,if_pos ok,actual_words_value]

theorem read_external_cost {w : Nat} (x : External w) :
    (readExternal x).bitOperations≤(25*x.words.size+16)*fee w+preflightFee x := by
  unfold readExternal
  split
  · exact Nat.add_le_add_right (actual_words_cost _) _
  · exact Nat.le_add_left _ _

def guardedRead {I : Instance} {b : Nat} (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : Bool :=
  match (readExternal x).value with
  | none => false
  | some words => verifyPacked I b fit words

theorem guarded_read_exact {I : Instance} {b : Nat} (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : guardedRead fit x=guarded fit x := by
  by_cases ok : BoundaryOK x
  · simp only [guardedRead,guarded,if_pos ok,read_external_good _ ok]
  · simp only [guardedRead,guarded,if_neg ok,read_external_bad _ ok]

end Ohlc.GuardedVerifier

