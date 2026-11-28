import WitnessSchedule.Directory
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace Ohlc.WitnessSchedule
open Weighted Tropical Efficient Witness Storage Bit Arena WitnessIntegration WitnessConstruction MatrixStore

def stepSpan (n : Nat) : Nat := 4*n+3
def stepWords (n : Nat) : Nat := 2*PowerStore.footprint n+14
def stepCost (n q : Nat) : Nat := 512*(n+1)^3*fee q

def joinRecord {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (dim : Dimension q n)
    (dir : Directory q) (x y : RootWords q) (room : H.next+stepSpan n<2^q) (len : dir.length.val≤H.next)
    (cnt : x.count.val+y.count.val<2^q)
    (fits : ∀i j,Fits q (dot H x.score y.score dim i j n (Nat.le_refl _)).value) : Action q (Current q) :=
  let m := storeProduct H large x.score y.score dim (show H.next+4*n+2<2^q by unfold stepSpan at room; omega) fits
  let f := layerFields large dir.head m.value.1 m.value.2 dir.length ⟨x.count.val+y.count.val,cnt⟩
    ⟨3,by omega⟩ x.stage y.stage
  let a := appendRecord m.heap space dir f (by
    have h : m.heap.next=H.next+4*n+2 := by
      dsimp only [m,storeProduct]
      rw [store_middle_next,product_next]
      omega
    unfold stepSpan at room
    omega) (by
    have h : m.heap.next=H.next+4*n+2 := by
      dsimp only [m,storeProduct]
      rw [store_middle_next,product_next]
      omega
    omega)
  ⟨a.value,a.heap,m.bitOperations+a.bitOperations+16*fee q⟩

attribute [local irreducible] storeProduct appendRecord PowerStore.identityStored

theorem join_layer_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (dim : Dimension q n)
    (p prev z mid stage cnt : Word q) (x y : Option (Word q)) (l r : Roots n)
    (record : StoredPreparation.Node H p space (layerFields large prev z mid stage cnt ⟨3,by omega⟩ x y))
    (a : MatrixRep H z dim (denseProduct l.matrix r.matrix))
    (b : MatrixRep H mid dim (tabulate (fun i j => middleWeight (productChoice l r i j))))
    (lx : RootFamily (x.map Fin.val) l) (ry : RootFamily (y.map Fin.val) r)
    (count : cnt.val=l.count+r.count) : LayerRep H large space p dim (productLayer l r) := by
  intro J ext i j
  have f := load_prepared_exact J p space _ (node_frame ext p space _ record)
  dsimp only [readLayer]
  rw [f]
  change (readJoin J z mid (child (StoredPreparation.flagWord large x.isSome) (x.getD (zeroWord q)))
    (child (StoredPreparation.flagWord large y.isSome) (y.getD (zeroWord q))) cnt dim i j).value=_
  rw [child_flag,child_flag]
  exact read_join_exact J z mid x y cnt dim l r
    (matrix_rep_extension ext _ _ _ a) (matrix_rep_extension ext _ _ _ b) lx ry count i j

theorem join_step_charge (n q m a : Nat) (hm : m≤400*(n+1)^3*fee q) (ha : a≤77*fee q) :
    m+a+16*fee q≤stepCost n q := by
  have h := Nat.mul_le_mul_right (fee q) (Nat.mul_le_mul_left 112 (Nat.one_le_pow 3 (n+1) (by omega)))
  dsimp only [stepCost]
  simp only [Nat.mul_one,Nat.mul_assoc] at *
  omega

structure StepOK {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (dim : Dimension q n)
    (out : Action q (Current q)) (s : Witness.State n) : Prop where
  dir : DirRep out.heap large space dim out.value.dir s.pool
  root : RootRep out.heap dim out.value.root s.roots
  frame : Extension H out.heap
  next : out.heap.next≤H.next+stepSpan n
  words : out.heap.allocatedWords≤H.allocatedWords+stepWords n
  cost : out.bitOperations≤stepCost n q

theorem join_step {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (dim : Dimension q n)
    (dir : Directory q) (x y : RootWords q) (room : H.next+stepSpan n<2^q)
    (cnt : x.count.val+y.count.val<2^q) (p : Pool n) (l r : Roots n)
    (pd : DirRep H large space dim dir p) (lx : RootRep H dim x l) (ry : RootRep H dim y r)
    (fits : ∀i j,Fits q (dot H x.score y.score dim i j n (Nat.le_refl _)).value) :
    StepOK H large space dim (joinRecord H large space dim dir x y room pd.small cnt fits) (multiply p l r) := by
  have room0 : H.next+4*n+2<2^q := by unfold stepSpan at room; omega
  let m := storeProduct H large x.score y.score dim room0 fits
  have ms := store_product_root H large x.score y.score dim room0 fits l r lx.1 ry.1
  have mn : m.heap.next=H.next+4*n+2 := ms.2.2.2.1
  have room1 : m.heap.next+1<2^q := by unfold stepSpan at room; omega
  let pm := dir_frame ms.2.2.1 pd
  let f := layerFields large dir.head m.value.1 m.value.2 dir.length
    (⟨x.count.val+y.count.val,cnt⟩ : Word q) ⟨3,by omega⟩ x.stage y.stage
  let a := appendRecord m.heap space dir f room1 pm.small
  have af := append_facts m.heap space dir f room1 pm.small
  have me : Extension m.heap a.heap := af.2.1
  have scores : MatrixRep a.heap m.value.1 dim (denseProduct l.matrix r.matrix) :=
    matrix_rep_extension me _ _ _ ms.1
  have middles : MatrixRep a.heap m.value.2 dim (tabulate (fun i j => middleWeight (productChoice l r i j))) :=
    matrix_rep_extension me _ _ _ ms.2.1
  have tc : x.count.val+y.count.val=l.count+r.count := by rw [lx.2.2,ry.2.2]
  have rep : LayerRep a.heap large space a.value.dir.head dim (productLayer l r) :=
    fun ext i j => join_layer_rep a.heap large space dim a.value.dir.head dir.head m.value.1 m.value.2 dir.length
      ⟨x.count.val+y.count.val,cnt⟩ x.stage y.stage l r af.1 scores middles lx.2.1 ry.2.1 tc ext i j
  have dirs := append_dir m.heap large space dim dir p pm f room1 rfl rfl (productLayer l r) rep
  have roots : RootRep a.heap dim a.value.root (multiply p l r).roots := by
    dsimp only [a]
    rw [append_root]
    refine ⟨?_,?_,tc⟩
    · rw [multiply_matrix]
      exact scores
    · change RootFamily (some dir.length.val)
        (freshRoots p.layers.length (l.count+r.count) (productLayer l r))
      rw [pd.length]
      exact fresh_family _ _ _
  have next : a.heap.next≤H.next+stepSpan n := by
    have an : a.heap.next=m.heap.next+1 := af.2.2.1
    unfold stepSpan
    omega
  have words : a.heap.allocatedWords≤H.allocatedWords+stepWords n := by
    have mw : m.heap.allocatedWords=H.allocatedWords+2*(n*(2*n+6)+n+2) := ms.2.2.2.2.1
    have aw : a.heap.allocatedWords=m.heap.allocatedWords+14 := af.2.2.2.1
    unfold stepWords PowerStore.footprint
    omega
  have cost : m.bitOperations+a.bitOperations+16*fee q≤stepCost n q :=
    join_step_charge n q _ _ ms.2.2.2.2.2 af.2.2.2.2
  dsimp only [joinRecord]
  exact ⟨dirs,roots,extension_trans ms.2.2.1 me,next,words,cost⟩

def identityRecord {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q)
    (dim : Dimension q n) (dir : Directory q) (room : H.next+stepSpan n<2^q) (len : dir.length.val≤H.next) :
    Action q (Current q) :=
  let z := PowerStore.identityStored H large dim (by unfold stepSpan at room; omega)
  let f := layerFields large dir.head z.value (zeroWord q) dir.length (zeroWord q) ⟨2,by omega⟩ none none
  let a := appendRecord z.heap space dir f (by
    dsimp only [z]
    rw [PowerStore.identity_next]
    unfold PowerStore.stride stepSpan at *
    omega) (by
    dsimp only [z]
    rw [PowerStore.identity_next]
    have : 0≤PowerStore.stride n := Nat.zero_le _
    omega)
  ⟨a.value,a.heap,z.bitOperations+a.bitOperations+16*fee q⟩

theorem identity_step {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q)
    (dim : Dimension q n) (dir : Directory q) (room : H.next+stepSpan n<2^q)
    (p : Pool n) (pd : DirRep H large space dim dir p) :
    StepOK H large space dim (identityRecord H large space dim dir room pd.small) (installIdentity p) := by
  have room0 : H.next+2*n+1<2^q := by unfold stepSpan at room; omega
  let z := PowerStore.identityStored H large dim room0
  have zn : z.heap.next=H.next+2*n+1 := PowerStore.identity_next H large dim room0
  have ze : Extension H z.heap := PowerStore.identity_extension H large dim room0
  have zc : z.bitOperations≤100*(n+1)^2*fee q := PowerStore.identity_cost H large dim room0
  have sz : (n+1)^2≤(n+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have zc' : z.bitOperations≤400*(n+1)^3*fee q := Nat.le_trans zc
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) sz))
  have zr := PowerStore.identity_rep H large dim room0
  rw [NumericalBit.identity_value,Total.identity_work_value] at zr
  have room1 : z.heap.next+1<2^q := by unfold stepSpan at room; omega
  let pm := dir_frame ze pd
  let f := layerFields large dir.head z.value (zeroWord q) dir.length (zeroWord q) ⟨2,by omega⟩ none none
  let a := appendRecord z.heap space dir f room1 pm.small
  have af := append_facts z.heap space dir f room1 pm.small
  have layer : LayerRep a.heap large space a.value.dir.head dim (identityLayer n) := by
    intro J ext i j
    have eq := load_prepared_exact J a.value.dir.head space f (node_frame ext _ _ _ af.1)
    dsimp only [readLayer]
    rw [eq,identity_layer_cell]
    rfl
  have dirs := append_dir z.heap large space dim dir p pm f room1 rfl rfl (identityLayer n) layer
  have roots : RootRep a.heap dim a.value.root (installIdentity p).roots := by
    dsimp only [a]
    rw [append_root]
    refine ⟨?_,?_,rfl⟩
    · rw [identity_install_matrix]
      exact matrix_rep_extension af.2.1 _ _ _ zr
    · change RootFamily (some dir.length.val) (freshRoots p.layers.length 0 (identityLayer n))
      rw [pd.length]
      exact fresh_family _ _ _
  have next : a.heap.next≤H.next+stepSpan n := by
    have an : a.heap.next=z.heap.next+1 := af.2.2.1
    unfold stepSpan
    omega
  have words : a.heap.allocatedWords≤H.allocatedWords+stepWords n := by
    have zw : z.heap.allocatedWords=H.allocatedWords+PowerStore.footprint n := PowerStore.identity_words H large dim room0
    have aw : a.heap.allocatedWords=z.heap.allocatedWords+14 := af.2.2.2.1
    unfold stepWords
    omega
  have cost : z.bitOperations+a.bitOperations+16*fee q≤stepCost n q :=
    join_step_charge n q _ _ zc' (Nat.le_trans af.2.2.2.2 (by have h := Nat.zero_le (fee q); omega))
  dsimp only [identityRecord]
  exact ⟨dirs,roots,extension_trans ze af.2.1,next,words,cost⟩

end Ohlc.WitnessSchedule

