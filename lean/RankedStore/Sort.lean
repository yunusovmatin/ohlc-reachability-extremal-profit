import RankedStore.InsertExact

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

theorem sort_charge_join (m F R S : Nat)
    (r : R≤256*(m+1)^2*F) (s : S≤64*(m+1)*F) :
    10*F+R+S+12*F≤256*(m+2)^2*F := by grind

theorem sort_nodes_step (m : Nat) : m^2+m+1≤(m+1)^2 := by
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

def sortEmpty {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) :
    IndexResult H large dim 0 0 (256*(0+1)^2) :=
  ⟨⟨zeroWord q,H,fee q⟩,extension_refl H,by change H.next≤H.next+0;omega,
    by change H.allocatedWords≤H.allocatedWords+4*0;omega,⟨[],rfl,IndexRep.nil⟩,
    by change fee q≤256*fee q;omega⟩

def sortJoin {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (m : Nat)
    (tail : IndexResult H large dim m (m^2) (256*(m+1)^2))
    (ins : IndexResult tail.result.heap large dim (m+1) (m+1) (64*(m+1)))
    (readCost : Nat) (readCharge : readCost=10*fee q) :
    IndexResult H large dim (m+1) ((m+1)^2) (256*(m+1+1)^2) := by
  let result : Action q (Word q):=⟨ins.result.value,ins.result.heap,
    readCost+tail.result.bitOperations+ins.result.bitOperations+12*fee q⟩
  refine ⟨result,extension_trans tail.extended ins.extended,?_,?_,ins.valid,?_⟩
  · have a:=tail.next_le;have b:=ins.next_le
    have algebra:=sort_nodes_step m
    change ins.result.heap.next≤_;omega
  · have a:=tail.words_le;have b:=ins.words_le
    have algebra:=Nat.mul_le_mul_left 4 (sort_nodes_step m)
    simp only [Nat.mul_add,Nat.mul_one] at algebra
    change ins.result.heap.allocatedWords≤_;omega
  · have h:=sort_charge_join m (fee q) tail.result.bitOperations ins.result.bitOperations tail.charged ins.charged
    change readCost+tail.result.bitOperations+ins.result.bitOperations+12*fee q≤_
    rw [readCharge];simpa only [Nat.add_assoc] using h

theorem sort_join_result {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (m : Nat)
    (tail : IndexResult H large dim m (m^2) (256*(m+1)^2))
    (ins : IndexResult tail.result.heap large dim (m+1) (m+1) (64*(m+1)))
    (readCost : Nat) (readCharge : readCost=10*fee q) :
    (sortJoin H large dim m tail ins readCost readCharge).result=
      ⟨ins.result.value,ins.result.heap,readCost+tail.result.bitOperations+ins.result.bitOperations+12*fee q⟩:=rfl

attribute [local irreducible] sortEmpty sortJoin insertCore readIndex

def sortCore {q n : Nat} (large : 12<2^q) (dim : Dimension q n) (labels : Word q) :
    (m : Nat)→(H : Heap q)→(ptr : Word q)→Valid H large dim ptr m→
    H.next+m^2<2^q→IndexResult H large dim m (m^2) (256*(m+1)^2)
  | 0,H,_,_,_=>sortEmpty H large dim
  | m+1,H,ptr,source,room=>
    let head:=readIndex H large dim ptr (valid_nonempty H large dim ptr source)
    let tail:=sortCore large dim labels m H head.value.2 (valid_tail H large dim ptr source)
      (by have h : m^2≤(m+1)^2:=Nat.pow_le_pow_left (by omega) 2;omega)
    let ins:=insertCore large dim labels head.value.1 m tail.result.heap tail.result.value tail.valid
      (by have h:=tail.next_le;have a:=sort_nodes_step m;omega)
    sortJoin H large dim m tail ins head.bitOperations (read_index_cost H large dim ptr _)

theorem sort_core_exact {q n : Nat} (large : 12<2^q) (dim : Dimension q n) (labels : Word q)
    (m : Nat) (H : Heap q) (ptr : Word q) (source : Valid H large dim ptr m) (room : H.next+m^2<2^q)
    (live : labels.val<H.next) (xs : List (Fin n)) (len : xs.length=m) (rep : IndexRep H large dim ptr xs) :
    IndexRep (sortCore large dim labels m H ptr source room).result.heap large dim
      (sortCore large dim labels m H ptr source room).result.value
      (NumericalBit.sort q (labelView H labels dim) xs).value := by
  induction m generalizing H ptr xs with
  | zero=>
    have nil : xs=[]:=List.eq_nil_iff_length_eq_zero.mpr len
    subst xs
    rw [sortCore]
    unfold sortEmpty
    exact IndexRep.nil
  | succ m ih=>
    cases xs with
    | nil=>simp only [List.length_nil] at len;omega
    | cons y ys=>
      let head:=readIndex H large dim ptr (valid_nonempty H large dim ptr source)
      let tailRoom : H.next+m^2<2^q:=by have h : m^2≤(m+1)^2:=Nat.pow_le_pow_left (by omega) 2;omega
      let tail:=sortCore large dim labels m H head.value.2 (valid_tail H large dim ptr source) tailRoom
      let insertRoom : tail.result.heap.next+m+1<2^q:=by
        have h:=tail.next_le;have a:=sort_nodes_step m;omega
      let ins:=insertCore large dim labels head.value.1 m tail.result.heap tail.result.value tail.valid insertRoom
      obtain ⟨next,node,rest⟩:=index_cons H large dim ptr y ys rep
      have eq:=read_index_exact H large dim ptr next y ys (valid_nonempty H large dim ptr source) node
      change head.value=(y,next) at eq
      have tailRep : IndexRep H large dim head.value.2 ys:=by rw [eq];exact rest
      have sorted:=ih H head.value.2 (valid_tail H large dim ptr source) tailRoom live ys
        (by simp only [List.length_cons] at len;omega) tailRep
      have view:=label_view_frame tail.extended labels live dim
      have insertRep:=insert_core_exact large dim labels head.value.1 m tail.result.heap tail.result.value tail.valid insertRoom
        (NumericalBit.sort q (labelView H labels dim) ys).value
        (by rw [NumericalBit.sort_length];simp only [List.length_cons] at len;omega) sorted
      have listEq : (NumericalBit.sort q (labelView H labels dim) (y::ys)).value=
          (NumericalBit.insert q (labelView tail.result.heap labels dim) head.value.1
            (NumericalBit.sort q (labelView H labels dim) ys).value).value:=by
        rw [view,eq];rfl
      rw [listEq,sortCore]
      change IndexRep (sortJoin H large dim m tail ins head.bitOperations _).result.heap large dim
        (sortJoin H large dim m tail ins head.bitOperations _).result.value _
      rw [sort_join_result]
      exact insertRep

end RankedStore
end Ohlc
