import RecordStore.Scalar
set_option autoImplicit false
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

/-- A retained scratch segment. References are valid for precisely the fields
    of this segment. Each field operation reads the represented word. -/
structure Bank (q k : Nat) where
  heap : Heap q
  ptr : Word q
  space : k+2<2^q
  live : ptr.val<heap.next
  extent : (heap.memory ptr ⟨1,by omega⟩).val=k

def bankOf {w : Nat} (x : Array (Word w)) (k base : Nat) (h : base+k≤x.size) (small : k≤22) :
    BitWork (Bank (parserWidth w) k) :=
  let a := allocateBlock x k base h small
  let space := fixed_space w k small
  let live := (fixed_allocation x k base h small).2.1
  ⟨⟨a.heap,a.value,space,live,by dsimp only [a,allocateBlock]; exact allocate_length _ _ _ _ _ _⟩,
    a.bitOperations+8*fee (parserWidth w)⟩

def raw {q k : Nat} (r : Bank q k) (i : Fin k) : BitWork (Word q) :=
  readWord r.heap r.ptr ⟨i.val+2,by have b:=r.space; have l:=i.isLt;omega⟩

theorem raw_address {q k : Nat} (r : Bank q k) (i : Fin k) :
    r.ptr.val<r.heap.next ∧
    2≤i.val+2 ∧ i.val+2<2+(r.heap.memory r.ptr ⟨1,by have b:=r.space;omega⟩).val ∧
    i.val+2<2^q := by
  have h := i.isLt
  have p := r.space
  rw [r.extent]
  exact ⟨r.live,by omega,by omega,by omega⟩

theorem bank_word {w : Nat} (x : Array (Word w)) (k base : Nat) (h : base+k≤x.size) (small : k≤22)
    (i : Fin k) :
    (raw (bankOf x k base h small).value i).value.val=(x[base+i.val]'(by have z:=i.isLt;omega)).val :=
  allocated_field x k base h small i

theorem bank_storage {w : Nat} (x : Array (Word w)) (k base : Nat) (h : base+k≤x.size) (small : k≤22) :
    (bankOf x k base h small).value.heap.allocatedWords=k+2 :=
  (fixed_allocation x k base h small).1

theorem bank_cost {w : Nat} (x : Array (Word w)) (k base : Nat) (h : base+k≤x.size) (small : k≤22) :
    (bankOf x k base h small).bitOperations≤(4*k+13)*fee (parserWidth w) := by
  let F := fee (parserWidth w)
  have a := allocate_cost (emptyHeap (parserWidth w)) (zeroWord _) k (fixed_space w k small)
    (by have f := fixed_space w k small; change 2<_;omega) (fieldWord x k base h) (2*F)
    (fun i => by have g:=parser_fee_mono w; simp only [fieldWord,arrayWord,F]; omega)
  change (allocateBlock x k base h small).bitOperations≤k*(2*F+2*F)+5*F at a
  rw [show 2*F+2*F=4*F by omega,Nat.mul_left_comm k 4 F] at a
  change (allocateBlock x k base h small).bitOperations+8*F≤(4*k+13)*F
  simp only [Nat.add_mul,Nat.mul_assoc] at a ⊢
  omega

def field {q k : Nat} (r : Bank q k) (i : Fin k) : BitWork Nat :=
  let v := raw r i
  ⟨v.value.val,v.bitOperations+fee q⟩

def literal (q v : Nat) : BitWork Nat := ⟨v,fee q⟩
def stepNat (q : Nat) (a : BitWork Nat) : BitWork Nat :=
  ⟨a.value+1,a.bitOperations+4*fee q⟩
def cmp (q : Nat) (p : Nat → Nat → Bool) (a b : BitWork Nat) : BitWork Bool :=
  ⟨p a.value b.value,a.bitOperations+b.bitOperations+4*fee q⟩
def isEq (q : Nat) := cmp q (fun x y=>decide (x=y))
def isLt (q : Nat) := cmp q (fun x y=>decide (x<y))
def isLe (q : Nat) := cmp q (fun x y=>decide (x≤y))
def both (q : Nat) (a b : BitWork Bool) : BitWork Bool :=
  ⟨a.value && b.value,a.bitOperations+b.bitOperations+3*fee q⟩
def either (q : Nat) (a b : BitWork Bool) : BitWork Bool :=
  ⟨a.value || b.value,a.bitOperations+b.bitOperations+3*fee q⟩

def finTest (q cap : Nat) (tag pay : BitWork Nat) : BitWork Bool :=
  either q (isEq q tag (literal q 1))
    (both q (isEq q tag (literal q 2)) (isLt q (stepNat q pay) (literal q cap)))

def weightTest (q cap : Nat) (tag pay : BitWork Nat) : BitWork Bool :=
  either q (both q (isEq q tag (literal q 0)) (isEq q pay (literal q 0))) (finTest q cap tag pay)

def refTest (q : Nat) (n d kind stage start finish : BitWork Nat) : BitWork Bool :=
  both q (both q (isLt q start n) (isLt q finish n))
    (either q (both q (isEq q kind (literal q 2)) (isLt q stage d))
      (both q (either q (isEq q kind (literal q 0)) (isEq q kind (literal q 1)))
        (isEq q stage (literal q 0))))

theorem fin_test_value (q cap : Nat) (tag pay : BitWork Nat) :
    (finTest q cap tag pay).value=finitePair cap tag.value pay.value := by
  simp [finTest,finitePair,either,both,isEq,isLt,cmp,literal,stepNat,Bool.decide_or,Bool.decide_and]

theorem weight_test_value (q cap : Nat) (tag pay : BitWork Nat) :
    (weightTest q cap tag pay).value=weightPair cap tag.value pay.value := by
  simp [weightTest,weightPair,fin_test_value,either,both,isEq,cmp,literal,Bool.decide_and]

theorem ref_test_value (q : Nat) (n d kind stage start finish : BitWork Nat) :
    (refTest q n d kind stage start finish).value=
      refFieldsOK n.value d.value kind.value stage.value start.value finish.value := by
  simp [refTest,refFieldsOK,both,either,isEq,isLt,cmp,literal,Bool.decide_and,Bool.decide_or,Bool.and_assoc]

theorem read_register_width {w k : Nat} (x : Array (Word w)) (base : Nat) (h : base+k≤x.size) (small : k≤22)
    (i : Fin k) :
    (field (bankOf x k base h small).value i).value<2^w ∧
    (field (bankOf x k base h small).value i).value+1<2^parserWidth w := by
  have f : (field (bankOf x k base h small).value i).value<2^w := by
    change (raw _ i).value.val<_
    rw [bank_word]
    exact Fin.isLt _
  have m := Nat.pow_lt_pow_right (show 1<2 by decide) (show w<parserWidth w by unfold parserWidth;omega)
  exact ⟨f,by omega⟩

end Ohlc.RecordStore


