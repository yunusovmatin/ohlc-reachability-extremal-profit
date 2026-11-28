import WitnessFinish
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage

/-- Exactly q bits, least significant bit first. -/
def wordBits : Nat → Nat → List Bool
  | 0,_ => []
  | q+1,n => (n%2=1) :: wordBits q (n/2)

def takeWord : (q : Nat) → List Bool → Option (Word q × List Bool)
  | 0,bs => some (⟨0,by decide⟩,bs)
  | _+1,[] => none
  | q+1,b::bs =>
    (takeWord q bs).map fun (n,rest) =>
      (⟨2*n.val+(if b then 1 else 0),by
        have h := n.isLt
        rw [Nat.pow_succ]
        cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega⟩,rest)

theorem word_bits_length (q n : Nat) : (wordBits q n).length=q := by
  induction q generalizing n with
  | zero => rfl
  | succ q ih => simp [wordBits,ih]

theorem take_word_append (q : Nat) (n : Word q) (tail : List Bool) :
    takeWord q (wordBits q n.val++tail)=some (n,tail) := by
  induction q generalizing tail with
  | zero =>
    have z : n.val=0 := by have h := n.isLt; change n.val<1 at h; omega
    have eq : (⟨0,by decide⟩ : Word 0)=n := Fin.ext z.symm
    simp only [wordBits,List.nil_append,takeWord,eq]
  | succ q ih =>
    let half : Word q := ⟨n.val/2,by
      have h : n.val<2^q*2 := n.isLt
      omega⟩
    have hx := ih half tail
    simp only [wordBits,List.cons_append,takeWord]
    change ((takeWord q (wordBits q half.val++tail)).map _)=_
    rw [hx]
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,and_true]
    apply Fin.ext
    change 2*(n.val/2)+(if decide (n.val%2=1) then 1 else 0)=n.val
    simp only [decide_eq_true_eq]
    split <;> omega

/-- Serialize consecutive fixed-width words without a length prefix. The
    outer format determines the exact number of words. -/
def wordStream {q : Nat} (ws : List (Word q)) : List Bool :=
  ws.foldr (fun w tail => wordBits q w.val++tail) []

def takeWords (q : Nat) : Nat → List Bool → Option (List (Word q) × List Bool)
  | 0,bs => some ([],bs)
  | k+1,bs => match takeWord q bs with
    | none => none
    | some (w,tail) => (takeWords q k tail).map (fun (ws,rest) => (w::ws,rest))

theorem word_stream_length {q : Nat} (ws : List (Word q)) :
    (wordStream ws).length=ws.length*q := by
  induction ws with
  | nil => simp [wordStream]
  | cons w ws ih =>
    change (wordBits q w.val++wordStream ws).length=(ws.length+1)*q
    rw [List.length_append,word_bits_length,ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem take_words_append {q : Nat} (ws : List (Word q)) (tail : List Bool) :
    takeWords q ws.length (wordStream ws++tail)=some (ws,tail) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have eq : wordStream (w::ws)++tail=wordBits q w.val++(wordStream ws++tail) := by
      change (wordBits q w.val++wordStream ws)++tail=_
      exact List.append_assoc _ _ _
    rw [eq]
    simp only [List.length_cons,takeWords,take_word_append]
    change (takeWords q ws.length (wordStream ws++tail)).map _=_
    rw [ih]
    rfl

def parseWords (q count : Nat) (bs : List Bool) : Option (List (Word q)) :=
  match takeWords q count bs with
  | some (ws,[]) => some ws
  | _ => none

theorem parse_words_roundtrip {q : Nat} (ws : List (Word q)) :
    parseWords q ws.length (wordStream ws)=some ws := by
  have h := take_words_append ws []
  rw [List.append_nil] at h
  rw [parseWords,h]

theorem take_word_length {q : Nat} {bs rest : List Bool} {w : Word q}
    (found : takeWord q bs=some (w,rest)) : bs.length=q+rest.length := by
  induction q generalizing bs rest with
  | zero =>
    cases found
    simp
  | succ q ih =>
    cases bs with
    | nil => cases found
    | cons b bs =>
      cases h : takeWord q bs with
      | none => simp [takeWord,h] at found
      | some p =>
        rcases p with ⟨x,tail⟩
        have eq : tail=rest := by
          simp only [takeWord,h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at found
          exact found.2
        subst tail
        have small := ih h
        simp only [List.length_cons]
        omega

theorem take_words_length {q k : Nat} {bs rest : List Bool} {ws : List (Word q)}
    (found : takeWords q k bs=some (ws,rest)) : bs.length=k*q+rest.length := by
  induction k generalizing bs rest ws with
  | zero =>
    cases found
    simp
  | succ k ih =>
    cases h : takeWord q bs with
    | none => simp [takeWords,h] at found
    | some p =>
      rcases p with ⟨w,tail⟩
      have len := take_word_length h
      cases h' : takeWords q k tail with
      | none =>
        simp [takeWords,h,h'] at found
      | some r =>
        rcases r with ⟨u,ending⟩
        have eq : ending=rest := by
          simp only [takeWords,h,h',Option.map_some,Option.some.injEq,Prod.mk.injEq] at found
          exact found.2
        subst ending
        have tailLen := ih h'
        rw [Nat.succ_mul]
        omega

theorem exact_stream_length {q k : Nat} {bs : List Bool} {ws : List (Word q)}
    (found : parseWords q k bs=some ws) : bs.length=k*q := by
  unfold parseWords at found
  split at found
  · rename_i words h
    simpa using take_words_length h
  · cases found

theorem reject_wrong_length (q k : Nat) (bs : List Bool) (bad : bs.length≠k*q) :
    parseWords q k bs=none := by
  cases found : parseWords q k bs with
  | none => rfl
  | some ws => exact False.elim (bad (exact_stream_length found))

end Ohlc.WitnessCertificate
