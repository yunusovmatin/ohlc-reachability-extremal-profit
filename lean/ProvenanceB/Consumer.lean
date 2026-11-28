import ProvenanceB.Overwrite
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
namespace Ohlc.ProvenanceB
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- Select a NEW owner only for a finite strict improvement. Equality retains
 the earlier candidate, matching the leftmost optimiser convention. -/
def takeNew {q : Nat} (old gain : Wire q) : Bool:=
 !(gain.tag.val==0) && !(preferLeft (decodeWire old) (decodeWire gain))

def preference {q n : Nat} (H : Heap q) (refs : Storage.Matrices q) (dim : Dimension q n) : Transfer q n→BitWork Bool
 | .skip=>⟨false,fee q⟩
 | .update one i j gain=>
   let row:=readWord H (if one then refs.one else refs.zero) (payloadOffset dim i)
   let old:=readWire H row.value dim j
   ⟨takeNew old.value gain,row.bitOperations+old.bitOperations+16*fee q⟩

theorem preference_cost {q n : Nat} (H : Heap q) (refs : Storage.Matrices q) (dim : Dimension q n) (t : Transfer q n) :
 (preference H refs dim t).bitOperations≤20*fee q := by
 cases t <;> simp only [preference,readWord,readWire] <;> omega

def pointerWire {q : Nat} (large : 12<2^q) (ptr : Word q) : Wire q:=⟨⟨1,by omega⟩,ptr⟩
theorem pointer_wire_value {q : Nat} (large : 12<2^q) (ptr : Word q) :
 decodeWire (pointerWire large ptr)=.finite (Int.ofNat ptr.val) := rfl

/-- Owner tables hold ORIGINAL candidate-node references, not pointer minima.
 Existing unchanged rows are shared; every changed row and outer vector is copied. -/
def ownerUpdate {q n : Nat} (H : Heap q) (large : 12<2^q) (owners : Storage.Matrices q)
 (dim : Dimension q n) (room : H.next+2<2^q) (ptr : Word q) (replace : Bool) : Transfer q n→Action q (Storage.Matrices q)
 | .skip=>⟨owners,H,2*fee q⟩
 | .update one i j _=>if replace then
   let changed:=overwriteMatrix H (if one then owners.one else owners.zero) dim room i j (pointerWire large ptr)
   ⟨if one then ⟨owners.zero,changed.value⟩ else ⟨changed.value,owners.one⟩,changed.heap,changed.bitOperations+4*fee q⟩
  else ⟨owners,H,2*fee q⟩

def ownerValue {q n : Nat} (P : Scatter.Matrices n) (ptr : Word q) (replace : Bool) : Transfer q n→Scatter.Matrices n
 | .skip=>P
 | .update one i j _=>if replace then
   if one then ⟨P.zero,Scatter.setCell P.one i j (.finite (Int.ofNat ptr.val))⟩
   else ⟨Scatter.setCell P.zero i j (.finite (Int.ofNat ptr.val)),P.one⟩
  else P

theorem owner_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (owners : Storage.Matrices q)
 (dim : Dimension q n) (room : H.next+2<2^q) (ptr : Word q) (replace : Bool) (t : Transfer q n) :
 (ownerUpdate H large owners dim room ptr replace t).bitOperations≤(24*n+36)*fee q := by
 cases t with
 | skip=>simp only [ownerUpdate,Nat.add_mul];omega
 | update one i j gain=>
   cases replace with
   | false=>simp only [ownerUpdate,Bool.false_eq_true,if_false,Nat.add_mul];omega
   | true=>
     have h:=overwrite_cost H (if one then owners.one else owners.zero) dim room i j (pointerWire large ptr)
     simp only [ownerUpdate,if_true,Nat.add_mul] at h ⊢
     omega

theorem owner_extension {q n : Nat} (H : Heap q) (large : 12<2^q) (owners : Storage.Matrices q)
 (dim : Dimension q n) (room : H.next+2<2^q) (ptr : Word q) (replace : Bool) (t : Transfer q n) :
 Extension H (ownerUpdate H large owners dim room ptr replace t).heap := by
 cases t with
 | skip=>exact extension_refl H
 | update one i j gain=>
   cases replace with
   | false=>exact extension_refl H
   | true=>exact overwrite_extension H (if one then owners.one else owners.zero) dim room i j (pointerWire large ptr)

theorem owner_next {q n : Nat} (H : Heap q) (large : 12<2^q) (owners : Storage.Matrices q)
 (dim : Dimension q n) (room : H.next+2<2^q) (ptr : Word q) (replace : Bool) (t : Transfer q n) :
 (ownerUpdate H large owners dim room ptr replace t).heap.next≤H.next+2 := by
 cases t with
 | skip=>simp only [ownerUpdate];omega
 | update one i j gain=>
   cases replace with
   | false=>simp only [ownerUpdate,Bool.false_eq_true,if_false];omega
   | true=>exact Nat.le_of_eq (overwrite_next H (if one then owners.one else owners.zero) dim room i j (pointerWire large ptr))

theorem owner_words {q n : Nat} (H : Heap q) (large : 12<2^q) (owners : Storage.Matrices q)
 (dim : Dimension q n) (room : H.next+2<2^q) (ptr : Word q) (replace : Bool) (t : Transfer q n) :
 (ownerUpdate H large owners dim room ptr replace t).heap.allocatedWords≤H.allocatedWords+3*n+4 := by
 cases t with
 | skip=>simp only [ownerUpdate];omega
 | update one i j gain=>
   cases replace with
   | false=>simp only [ownerUpdate,Bool.false_eq_true,if_false];omega
   | true=>exact Nat.le_of_eq (overwrite_words H (if one then owners.one else owners.zero) dim room i j (pointerWire large ptr))

theorem owner_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (owners : Storage.Matrices q)
 (dim : Dimension q n) (room : H.next+2<2^q) (ptr : Word q) (replace : Bool) (t : Transfer q n)
 (P : Scatter.Matrices n) (rep : PairRep H owners dim P) :
 PairRep (ownerUpdate H large owners dim room ptr replace t).heap
  (ownerUpdate H large owners dim room ptr replace t).value dim (ownerValue P ptr replace t) := by
 cases t with
 | skip=>exact rep
 | update one i j gain=>
   cases replace with
   | false=>exact rep
   | true=>
     cases one with
     | false=>exact ⟨overwrite_rep H owners.zero dim room P.zero rep.zero i j (pointerWire large ptr),
       matrix_rep_extension (overwrite_extension H owners.zero dim room i j (pointerWire large ptr)) _ dim _ rep.one⟩
     | true=>exact ⟨matrix_rep_extension (overwrite_extension H owners.one dim room i j (pointerWire large ptr)) _ dim _ rep.zero,
       overwrite_rep H owners.one dim room P.one rep.one i j (pointerWire large ptr)⟩

/-- One real numeric packet/update, followed by one charged owner overwrite.
 No native Cache, canonical vertex list or decoded Code is supplied. -/
def attach {q n : Nat} (H : Heap q) (large : 12<2^q) (refs owners : Storage.Matrices q)
 (dim : Dimension q n) (room : H.next+5<2^q) (ptr : Word q) (t : Transfer q n) :
 Action q (Storage.Matrices q×Storage.Matrices q) :=
 let old:=preference H refs dim t
 let moved:=emitConsume H large refs dim (by omega) t
 let kept:=ownerUpdate moved.heap large owners dim (by
   have h:=emit_consume_next H large refs dim (by omega) t
   change moved.heap.next≤H.next+3 at h;omega) ptr old.value t
 ⟨(moved.value,kept.value),kept.heap,old.bitOperations+moved.bitOperations+kept.bitOperations+20*fee q⟩

theorem attach_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (refs owners : Storage.Matrices q)
 (dim : Dimension q n) (room : H.next+5<2^q) (ptr : Word q) (t : Transfer q n) :
 (attach H large refs owners dim room ptr t).bitOperations≤(48*n+201)*fee q := by
 have a:=preference_cost H refs dim t
 have b:=emit_consume_cost H large refs dim (show H.next+3<2^q by omega) t
 have c:=owner_cost (emitConsume H large refs dim (by omega) t).heap large owners dim (by
   have h:=emit_consume_next H large refs dim (by omega) t;omega) ptr (preference H refs dim t).value t
 unfold attach
 simp only [Nat.add_mul,Nat.add_assoc,Nat.mul_assoc] at a b c ⊢
 omega

theorem attach_extension {q n : Nat} (H : Heap q) (large : 12<2^q) (refs owners : Storage.Matrices q)
 (dim : Dimension q n) (room : H.next+5<2^q) (ptr : Word q) (t : Transfer q n) :
 Extension H (attach H large refs owners dim room ptr t).heap := by
 exact extension_trans (emit_consume_extension H large refs dim (by omega) t)
  (owner_extension _ large owners dim _ ptr _ t)

theorem attach_next {q n : Nat} (H : Heap q) (large : 12<2^q) (refs owners : Storage.Matrices q)
 (dim : Dimension q n) (room : H.next+5<2^q) (ptr : Word q) (t : Transfer q n) :
 (attach H large refs owners dim room ptr t).heap.next≤H.next+5 := by
 have first:=emit_consume_next H large refs dim (show H.next+3<2^q by omega) t
 have second:=owner_next (emitConsume H large refs dim (by omega) t).heap large owners dim (by omega) ptr (preference H refs dim t).value t
 exact Nat.le_trans second (by omega)

theorem attach_words {q n : Nat} (H : Heap q) (large : 12<2^q) (refs owners : Storage.Matrices q)
 (dim : Dimension q n) (room : H.next+5<2^q) (ptr : Word q) (t : Transfer q n) :
 (attach H large refs owners dim room ptr t).heap.allocatedWords≤H.allocatedWords+6*n+16 := by
 have first:=emit_consume_words H large refs dim (show H.next+3<2^q by omega) t
 have h:=emit_consume_next H large refs dim (show H.next+3<2^q by omega) t
 have second:=owner_words (emitConsume H large refs dim (by omega) t).heap large owners dim (by omega) ptr (preference H refs dim t).value t
 exact Nat.le_trans second (by omega)

theorem attach_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (refs owners : Storage.Matrices q)
 (dim : Dimension q n) (room : H.next+5<2^q) (ptr : Word q) (t : Transfer q n)
 (D P : Scatter.Matrices n) (num : PairRep H refs dim D) (own : PairRep H owners dim P) :
 PairRep (attach H large refs owners dim room ptr t).heap
  (attach H large refs owners dim room ptr t).value.1 dim (transferValue D t) ∧
 PairRep (attach H large refs owners dim room ptr t).heap
  (attach H large refs owners dim room ptr t).value.2 dim (ownerValue P ptr (preference H refs dim t).value t) := by
 let moved:=emitConsume H large refs dim (show H.next+3<2^q by omega) t
 have e:=emit_consume_extension H large refs dim (show H.next+3<2^q by omega) t
 have on : PairRep moved.heap owners dim P:=⟨matrix_rep_extension e _ dim _ own.zero,matrix_rep_extension e _ dim _ own.one⟩
 have un:=emit_consume_rep H large refs dim (show H.next+3<2^q by omega) t D num
 have room2 : moved.heap.next+2<2^q:=by have h:=emit_consume_next H large refs dim (show H.next+3<2^q by omega) t;change moved.heap.next≤H.next+3 at h;omega
 have ex:=owner_extension moved.heap large owners dim room2 ptr (preference H refs dim t).value t
 exact ⟨⟨matrix_rep_extension ex _ dim _ un.zero,matrix_rep_extension ex _ dim _ un.one⟩,
  owner_rep moved.heap large owners dim room2 ptr _ t P on⟩
end Ohlc.ProvenanceB
