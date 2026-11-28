import MatrixStore.References

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace MatrixStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- Proof-only index order, never an executable input list. -/
def below (n : Nat) : (m : Nat)→m≤n→List (Fin n)
  | 0,_=>[]
  | m+1,h=>below n m (by omega)++[⟨m,by omega⟩]

theorem below_length (n m : Nat) (h : m≤n) : (below n m h).length=m := by
  induction m with
  | zero=>rfl
  | succ m ih=>simp only [below,List.length_append,List.length_singleton,ih]

theorem below_get (n m : Nat) (h : m≤n) (k : Nat) (hk : k<m) :
    (below n m h)[k]'(by rw [below_length];exact hk)=⟨k,by omega⟩ := by
  induction m with
  | zero=>omega
  | succ m ih=>
    by_cases lt : k<m
    · simp only [below,List.getElem_append,below_length,lt,if_pos]
      exact ih (by omega) lt
    · have eq : k=m:=by omega
      subst k
      simp only [below,List.getElem_append,below_length,Nat.lt_irrefl,dite_false,Nat.sub_self,List.getElem_cons_zero]

theorem below_full (n : Nat) : below n n (Nat.le_refl _)=List.finRange n := by
  apply List.ext_getElem
  · rw [below_length,List.length_finRange]
  · intro k hk h2
    rw [below_get n n (Nat.le_refl _) k (by rw [below_length] at hk;exact hk),List.getElem_finRange]
    apply Fin.ext;rfl

/-- Allocate each row and a two-reference link. No typed row-vector list is
    carried. A final outer builder traverses these actual stored links. -/
def buildRows {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (f : Fin n→Fin n→BitWork (Wire q)) :
    (m : Nat)→m≤n→(H : Heap q)→Word q→H.next+2*m<2^q→Action q (Word q)
  | 0,_,H,head,_=>⟨head,H,fee q⟩
  | m+1,hm,H,head,room=>
    let row:=makeRow H dim (by omega) (f ⟨m,by omega⟩)
    let node:=putRef row.heap large row.value head (by
      dsimp only [row,makeRow];rw [allocate_next];omega)
    let tail:=buildRows large dim f m (by omega) node.heap node.value (by
      dsimp only [node];rw [put_ref_next];dsimp only [row,makeRow];rw [allocate_next];omega)
    ⟨tail.value,tail.heap,row.bitOperations+node.bitOperations+tail.bitOperations+12*fee q⟩

theorem build_rows_next {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (f : Fin n→Fin n→BitWork (Wire q)) (m : Nat) (hm : m≤n) (H : Heap q) (head : Word q)
    (room : H.next+2*m<2^q) :
    (buildRows large dim f m hm H head room).heap.next=H.next+2*m := by
  induction m generalizing H head with
  | zero=>simp only [buildRows,Nat.mul_zero,Nat.add_zero]
  | succ m ih=>
    dsimp only [buildRows]
    rw [ih,put_ref_next]
    dsimp only [makeRow];rw [allocate_next];omega

theorem build_rows_words {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (f : Fin n→Fin n→BitWork (Wire q)) (m : Nat) (hm : m≤n) (H : Heap q) (head : Word q)
    (room : H.next+2*m<2^q) :
    (buildRows large dim f m hm H head room).heap.allocatedWords=H.allocatedWords+m*(2*n+6) := by
  induction m generalizing H head with
  | zero=>simp only [buildRows,Nat.zero_mul,Nat.add_zero]
  | succ m ih=>
    dsimp only [buildRows]
    rw [ih,put_ref_words,make_row_words]
    simp only [Nat.add_mul,Nat.one_mul];omega

theorem build_rows_extension {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (f : Fin n→Fin n→BitWork (Wire q)) (m : Nat) (hm : m≤n) (H : Heap q) (head : Word q)
    (room : H.next+2*m<2^q) : Extension H (buildRows large dim f m hm H head room).heap := by
  induction m generalizing H head with
  | zero=>exact extension_refl H
  | succ m ih=>
    dsimp only [buildRows]
    exact extension_trans (extension_trans (allocate_extension H _ _ _ _ _) (put_ref_extension _ large _ _ _)) (ih _ _ _ _)

theorem build_rows_rep {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (f : Fin n→Fin n→BitWork (Wire q)) (m : Nat) (hm : m≤n) (H : Heap q) (head : Word q)
    (room : H.next+2*m<2^q) (xs : List (Fin n))
    (rep : RowsRep H large dim (fun i j=>decodeWire (f i j).value) head xs) :
    RowsRep (buildRows large dim f m hm H head room).heap large dim (fun i j=>decodeWire (f i j).value)
      (buildRows large dim f m hm H head room).value (below n m hm++xs) := by
  induction m generalizing H head xs with
  | zero=>exact rep
  | succ m ih=>
    let row:=makeRow H dim (show H.next+1<2^q by omega) (f ⟨m,by omega⟩)
    let node:=putRef row.heap large row.value head (by dsimp only [row,makeRow];rw [allocate_next];omega)
    have rowext : Extension H row.heap:=allocate_extension H _ _ _ _ _
    have ext:=put_ref_extension row.heap large row.value head (show row.heap.next+1<2^q by dsimp only [row,makeRow];rw [allocate_next];omega)
    have rrep:=row_rep_extension ext row.value dim (fun j=>decodeWire (f ⟨m,by omega⟩ j).value)
      (make_row_rep H dim (show H.next+1<2^q by omega) (f ⟨m,by omega⟩))
    have old:=rows_extension (extension_trans rowext ext) large dim (fun i j=>decodeWire (f i j).value) head xs rep
    have link:=put_ref_node row.heap large row.value head (show row.heap.next+1<2^q by dsimp only [row,makeRow];rw [allocate_next];omega)
    have start:=RowsRep.cons node.value row.value head (⟨m,by omega⟩ : Fin n) xs link rrep old
    have tail:=ih (by omega) node.heap node.value (by
      dsimp only [node];rw [put_ref_next];dsimp only [row,makeRow];rw [allocate_next];omega) (⟨m,by omega⟩::xs) start
    simpa only [buildRows,below,List.append_assoc,List.singleton_append] using tail

theorem build_rows_cost {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (f : Fin n→Fin n→BitWork (Wire q)) (B : Nat) (bound : ∀i j,(f i j).bitOperations≤B)
    (m : Nat) (hm : m≤n) (H : Heap q) (head : Word q) (room : H.next+2*m<2^q) :
    (buildRows large dim f m hm H head room).bitOperations≤m*((2*n)*(B+4*fee q)+28*fee q)+fee q := by
  induction m generalizing H head with
  | zero=>simp only [buildRows,Nat.zero_mul,Nat.zero_add];exact Nat.le_refl _
  | succ m ih=>
    have rc:=make_row_cost H dim (show H.next+1<2^q by omega) (f ⟨m,by omega⟩) B (bound ⟨m,by omega⟩)
    let row:=makeRow H dim (show H.next+1<2^q by omega) (f ⟨m,by omega⟩)
    have pc:=put_ref_cost row.heap large row.value head (show row.heap.next+1<2^q by dsimp only [row,makeRow];rw [allocate_next];omega)
    let node:=putRef row.heap large row.value head (show row.heap.next+1<2^q by dsimp only [row,makeRow];rw [allocate_next];omega)
    have tail:=ih (by omega) node.heap node.value (show node.heap.next+2*m<2^q by
      dsimp only [node];rw [put_ref_next];dsimp only [row,makeRow];rw [allocate_next];omega)
    change row.bitOperations≤_ at rc
    change node.bitOperations≤_ at pc
    dsimp only [buildRows]
    change row.bitOperations+node.bitOperations+_+12*fee q≤_
    dsimp only [node,row] at rc pc tail ⊢
    simp only [Nat.add_mul,Nat.one_mul] at *
    omega

end MatrixStore
end Ohlc
