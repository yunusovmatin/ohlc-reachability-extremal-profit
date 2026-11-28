import CompleteVerifier
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical

def fieldWord {w : Nat} (a : Array (Word w)) (k base : Nat) (backed : base+k≤a.size)
    (i : Fin k) : BitWork (Word (parserWidth w)) :=
  let read := arrayWord a ⟨base+i.val,by have h:=i.isLt;omega⟩
  let widened : Word (parserWidth w) := ⟨read.value.val,
    Nat.lt_of_lt_of_le read.value.isLt (Nat.pow_le_pow_right (by decide) (by unfold parserWidth;omega))⟩
  ⟨widened,read.bitOperations+fee (parserWidth w)⟩

theorem fixed_space (w k : Nat) (small : k≤22) : k+2<2^parserWidth w := by
  have h := Nat.pow_le_pow_right (show 0<2 by decide) (show 10≤parserWidth w by unfold parserWidth;omega)
  omega

def allocateBlock {w : Nat} (a : Array (Word w)) (k base : Nat) (backed : base+k≤a.size)
    (small : k≤22) : Action (parserWidth w) (Word (parserWidth w)) :=
  allocate (emptyHeap _) (zeroWord _) k (fixed_space w k small)
    (by have h := fixed_space w k small; change 2<_; omega) (fieldWord a k base backed)

theorem allocated_field {w : Nat} (a : Array (Word w)) (k base : Nat) (backed : base+k≤a.size)
    (small : k≤22) (i : Fin k) :
    let block := allocateBlock a k base backed small
    (block.heap.memory block.value ⟨i.val+2,by have h:=i.isLt; have b:=fixed_space w k small;omega⟩).val=
      (a[base+i.val]'(by have h:=i.isLt;omega)).val := by
  dsimp only
  rw [allocateBlock,allocate_payload]
  rfl

/-- Read a stored scratch block and release it by leaving its local scope.
    The length, segment and every offset are determined before the reads. -/
def readScratch {w q : Nat} (H : Heap q) (ptr : Word q) (k : Nat)
    (space : k+2<2^q)
    (fits : ∀ i : Fin k, (H.memory ptr ⟨i.val+2,by have h:=i.isLt;omega⟩).val<2^w) :
    (n offset : Nat) → offset+n≤k → BitWork (List (Word w))
  | 0,_,_ => ⟨[],3*fee q⟩
  | n+1,offset,h =>
    let i : Fin k := ⟨offset,by omega⟩
    let r := readWord H ptr ⟨i.val+2,by have e:=i.isLt;omega⟩
    let tail := readScratch H ptr k space fits n (offset+1) (by omega)
    ⟨⟨r.value.val,fits i⟩::tail.value,r.bitOperations+tail.bitOperations+8*fee q⟩

theorem scratch_value {w q : Nat} (H : Heap q) (ptr : Word q) (k : Nat) (space : k+2<2^q)
    (fits : ∀ i : Fin k,(H.memory ptr ⟨i.val+2,by have h:=i.isLt;omega⟩).val<2^w)
    (a : Array (Word w)) (base : Nat) (backed : base+k≤a.size)
    (cells : ∀ i : Fin k, (H.memory ptr ⟨i.val+2,by have h:=i.isLt;omega⟩).val=
      (a[base+i.val]'(by have h:=i.isLt;omega)).val)
    (n offset : Nat) (extent : offset+n≤k) :
    (readScratch H ptr k space fits n offset extent).value=(a.toList.drop (base+offset)).take n := by
  induction n generalizing offset with
  | zero => rfl
  | succ n ih =>
    have addr : base+offset<a.toList.length := by rw [Array.length_toList]; omega
    rw [List.drop_eq_getElem_cons addr,List.take_succ_cons]
    simp only [readScratch,ih,readWord,Array.getElem_toList,Nat.add_assoc]
    congr 1
    exact Fin.ext (cells ⟨offset,by omega⟩)

theorem scratch_cost {w q : Nat} (H : Heap q) (ptr : Word q) (k : Nat) (space : k+2<2^q)
    (fits : ∀ i : Fin k,(H.memory ptr ⟨i.val+2,by have h:=i.isLt;omega⟩).val<2^w)
    (n offset : Nat) (extent : offset+n≤k) :
    (readScratch H ptr k space fits n offset extent).bitOperations=(9*n+3)*fee q := by
  induction n generalizing offset with
  | zero => simp [readScratch]
  | succ n ih =>
    simp only [readScratch,ih,readWord,Nat.mul_add,Nat.mul_one,Nat.add_mul]
    omega

def fixedRead {w : Nat} (a : Array (Word w)) (k base : Nat) (backed : base+k≤a.size) (small : k≤22) :
    BitWork (List (Word w)) :=
  let block := allocateBlock a k base backed small
  let room := fixed_space w k small
  let fits : ∀ i : Fin k, (block.heap.memory block.value ⟨i.val+2,by have h:=i.isLt;omega⟩).val<2^w :=
    fun i => (allocated_field a k base backed small i).symm ▸ (a[base+i.val]'(by have h:=i.isLt;omega)).isLt
  let out := readScratch block.heap block.value k room fits k 0 (by omega)
  ⟨out.value,block.bitOperations+out.bitOperations⟩

theorem fixed_read_value {w : Nat} (a : Array (Word w)) (k base : Nat) (backed : base+k≤a.size) (small : k≤22) :
    (fixedRead a k base backed small).value=(a.toList.drop base).take k := by
  unfold fixedRead
  dsimp only
  rw [scratch_value _ _ _ _ _ a base backed (allocated_field a k base backed small)]
  rw [Nat.add_zero]

theorem fixed_read_cost {w : Nat} (a : Array (Word w)) (k base : Nat) (backed : base+k≤a.size) (small : k≤22) :
    (fixedRead a k base backed small).bitOperations≤(17*k+8)*fee (parserWidth w) := by
  let F := fee (parserWidth w)
  have alloc := allocate_cost (emptyHeap (parserWidth w)) (zeroWord _) k
    (fixed_space w k small) (by have h := fixed_space w k small; change 2<_;omega)
    (fieldWord a k base backed) (2*F) (fun i => by
      have h := parser_fee_mono w
      dsimp only [fieldWord,arrayWord,F]
      omega)
  change (allocateBlock a k base backed small).bitOperations≤k*(2*F+2*F)+5*F at alloc
  unfold fixedRead
  dsimp only
  rw [scratch_cost]
  change _≤(17*k+8)*F
  rw [show 2*F+2*F=4*F by omega,Nat.mul_left_comm k 4 F] at alloc
  dsimp only [F] at alloc ⊢
  simp only [Nat.add_mul,Nat.mul_assoc] at alloc ⊢
  omega

theorem fixed_allocation {w : Nat} (a : Array (Word w)) (k base : Nat)
    (backed : base+k≤a.size) (small : k≤22) :
    let s := allocateBlock a k base backed small
    s.heap.allocatedWords=k+2 ∧ s.value.val<s.heap.next ∧
    (∀ i : Fin k, i.val+2<s.heap.allocatedWords) := by
  dsimp only
  simp only [allocateBlock,allocate_words,allocate_id,allocate_next,emptyHeap,Nat.zero_add]
  exact ⟨trivial,by decide,fun i=>Nat.add_lt_add_right i.isLt 2⟩

end Ohlc.ParserRepair


