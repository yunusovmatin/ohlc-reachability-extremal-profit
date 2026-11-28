import StoredNodes.Payload
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys

/-- Read the wire payload directly from the physical array. The fixed-width
    header is skipped without rebuilding a packet or decoded-cell list. -/
def copyPool {w : Nat} (src : Array (Word w)) (base p : Nat)
    (backed : base+15+22*p≤src.size) (space : 22*p+2<2^w) (room : 2<2^w) :
    Action w (Word w) :=
  allocate (emptyHeap w) ⟨1,by omega⟩ (22*p) space (by exact room) (fun i =>
    let read := arrayWord src ⟨base+15+i.val,by have h := i.isLt; omega⟩
    ⟨read.value,read.bitOperations+8*fee w⟩)

structure WirePool {w : Nat} (H : Heap w) (ptr : Word w) (p : Nat)
    (space : 22*p+2<2^w) (fields : List (Word w)) : Prop where
  live : ptr.val<H.next
  tag : (H.memory ptr (zeroWord w)).val=1
  length : (H.memory ptr ⟨1,by omega⟩).val=22*p
  fields_len : fields.length=22*p
  contents : ∀i : Fin (22*p),
    H.memory ptr ⟨i.val+2,by have h := i.isLt; omega⟩=fields[i.val]'(by rw [fields_len]; exact i.isLt)

theorem pool_backed {w : Nat} (src : Array (Word w)) (base : Nat)
    (large : 12<2^w) (id : Fin 10) (a : QueryImage w) (rest : List (Word w))
    (parsed : takePackedQuery large id (src.toList.drop base)=some (a,rest)) :
    base+15+22*a.cells.length≤src.size := by
  have payload := packed_query_payload large id _ rest a parsed
  have len := congrArg List.length payload
  rw [List.length_drop,Array.length_toList,List.length_append,List.length_append,header_fields_length,
    Witness.flat_length _ _ 22 (fun t _ => slot_fields_length t),Nat.mul_comm a.cells.length 22] at len
  omega

theorem pool_space {w : Nat} (x : External w) (ok : BoundaryOK x)
    (base p : Nat) (backed : base+15+22*p≤x.words.size) : 22*p+2<2^w := by
  have cap := ok.2.2
  rw [ok.2.1] at cap
  omega

theorem payload_length {w : Nat} (a : QueryImage w) : (a.cells.flatMap slotFields).length=22*a.cells.length := by
  rw [Witness.flat_length _ _ 22 (fun t _ => slot_fields_length t)]
  exact Nat.mul_comm _ _

theorem array_pool_slice {w : Nat} (src : Array (Word w)) (base : Nat)
    (large : 12<2^w) (id : Fin 10) (a : QueryImage w) (rest : List (Word w))
    (parsed : takePackedQuery large id (src.toList.drop base)=some (a,rest))
    (i : Fin (22*a.cells.length)) :
    src[base+15+i.val]'(by have h:=pool_backed src base large id a rest parsed; have hi:=i.isLt;omega)=
      (a.cells.flatMap slotFields)[i.val]'(by
        rw [payload_length]
        exact i.isLt) := by
  have payload := packed_query_payload large id _ rest a parsed
  have eq := congrArg (fun words : List (Word w) => words[15+i.val]?) payload
  dsimp only at eq
  rw [List.getElem?_drop] at eq
  rw [List.getElem?_append_left (by
    rw [List.length_append,header_fields_length,payload_length]
    have h:=i.isLt;omega),List.getElem?_append_right (by rw [header_fields_length];omega),
    header_fields_length,Nat.add_sub_cancel_left] at eq
  rw [List.getElem?_eq_getElem (by
    rw [Array.length_toList]
    have h:=pool_backed src base large id a rest parsed
    have hi:=i.isLt
    omega),List.getElem?_eq_getElem (by
    rw [payload_length]
    exact i.isLt),Option.some.injEq] at eq
  simpa only [Array.getElem_toList,Nat.add_assoc] using eq

theorem pool_copy_value {w : Nat} (src : Array (Word w)) (base : Nat)
    (large : 12<2^w) (id : Fin 10) (a : QueryImage w) (rest : List (Word w))
    (parsed : takePackedQuery large id (src.toList.drop base)=some (a,rest))
    (backed : base+15+22*a.cells.length≤src.size) (space : 22*a.cells.length+2<2^w) :
    let out := copyPool src base a.cells.length backed space (by omega)
    WirePool out.heap out.value a.cells.length space (a.cells.flatMap slotFields) ∧
      out.heap.next=2 ∧ out.heap.allocatedWords=22*a.cells.length+2 ∧
      out.bitOperations≤(242*a.cells.length+5)*fee w := by
  dsimp only
  have len : (a.cells.flatMap slotFields).length=22*a.cells.length := by
    rw [Witness.flat_length _ _ 22 (fun t _ => slot_fields_length t),Nat.mul_comm]
  have charge := allocate_cost (emptyHeap w) ⟨1,by omega⟩ (22*a.cells.length) space (by exact Nat.lt_trans (by decide : 2<12) large)
    (fun i =>
      let read := arrayWord src ⟨base+15+i.val,by have h:=i.isLt;omega⟩
      ⟨read.value,read.bitOperations+8*fee w⟩) (9*fee w)
      (fun _ => by dsimp only [arrayWord]; omega)
  refine ⟨⟨?_,?_,?_,len,?_⟩,?_,?_,?_⟩
  · simp [copyPool,allocate_id,allocate_next,emptyHeap]
  · rw [copyPool,allocate_tag]
  · exact allocate_length _ _ _ _ _ _
  · intro i
    rw [copyPool,allocate_payload]
    exact array_pool_slice src base large id a rest parsed i
  · simp only [copyPool,allocate_next,emptyHeap]
  · simp only [copyPool,allocate_words,emptyHeap,Nat.zero_add]
  · change (copyPool src base a.cells.length backed space _).bitOperations≤_
    unfold copyPool
    have c : (22*a.cells.length)*(9*fee w+2*fee w)+5*fee w=(242*a.cells.length+5)*fee w := by
      rw [←Nat.add_mul]
      change (22*a.cells.length)*(11*fee w)+5*fee w=_
      rw [Nat.mul_mul_mul_comm,Nat.add_mul,Nat.mul_assoc]
      rw [←Nat.mul_assoc 22 11,Nat.mul_assoc 242]
    exact Nat.le_trans charge (Nat.le_of_eq c)

end Ohlc.StoredNodes

