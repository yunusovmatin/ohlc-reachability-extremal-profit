import ProvenancePass.Bounds
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.ProvenancePass
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

def readMatrix {q n : Nat} (H : Heap q) (ref : Word q) (dim : Dimension q n) : BitWork (Dense n) :=
  NumericalBit.matrix (q+3) (fun i j => readCell H ref dim i j)

theorem read_matrix_rep {q n : Nat} (H : Heap q) (ref : Word q) (dim : Dimension q n)
    (D : Dense n) (rep : MatrixRep H ref dim D) : (readMatrix H ref dim).value=D := by
  rw [readMatrix,NumericalBit.matrix_value]
  have point : (fun i j => (readCell H ref dim i j).value)=entries D := by
    funext i j
    exact read_cell_value H ref dim D rep i j
  rw [point,tabulate_entries]

theorem read_matrix_cost (I : Instance) (b : Nat) {n : Nat}
    (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (dim : Dimension (globalWidth I b) n) :
    (readMatrix H ref dim).bitOperations≤120000000*(n+1)^2*(combinedWidth I b)^2 := by
  let q := globalWidth I b
  let L := combinedWidth I b
  have w : q+4≤84*L := by
    have lin := global_width_linear I b
    have pos := count_log_positive I
    dsimp only [q,L] at *
    unfold combinedWidth at *
    omega
  have scaled := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left w 2)
  have norm : 128*(84*L)^2=903168*L^2 := by
    rw [Nat.mul_pow,←Nat.mul_assoc]
  rw [norm] at scaled
  have small : NumericalBit.cellFee (q+3)≤1000000*L^2 := by
    change 128*(q+4)^2≤_
    omega
  have h := NumericalBit.matrix_bound (q+3) (5*fee q) (fun i j => readCell H ref dim i j)
    (fun i j => by rw [read_cell_cost]; exact Nat.le_refl _)
    (fun i j => wire_width (global_width_positive I b) _)
  exact Nat.le_trans h (Preparation1A.matrix_counter_arithmetic n _ _ _ (global_fee_linear I b) small)

def readTables {q n : Nat} (H : Heap q) (refs owners : Storage.Matrices q) (dim : Dimension q n) :
    BitWork (Scatter.Matrices n × Scatter.Matrices n) :=
  let zero := readMatrix H refs.zero dim
  let one := readMatrix H refs.one dim
  let zeroOwners := readMatrix H owners.zero dim
  let oneOwners := readMatrix H owners.one dim
  ⟨(⟨zero.value,one.value⟩,⟨zeroOwners.value,oneOwners.value⟩),
    zero.bitOperations+one.bitOperations+zeroOwners.bitOperations+oneOwners.bitOperations+24*fee q⟩

theorem read_tables_rep {q n : Nat} (H : Heap q) (refs owners : Storage.Matrices q) (dim : Dimension q n)
    (D P : Scatter.Matrices n) (num : PairRep H refs dim D) (own : PairRep H owners dim P) :
    (readTables H refs owners dim).value=(D,P) := by
  simp only [readTables,read_matrix_rep H refs.zero dim D.zero num.zero,read_matrix_rep H refs.one dim D.one num.one,
    read_matrix_rep H owners.zero dim P.zero own.zero,read_matrix_rep H owners.one dim P.one own.one]

theorem read_tables_cost (I : Instance) (b : Nat) {n : Nat}
    (H : Heap (globalWidth I b)) (refs owners : Storage.Matrices (globalWidth I b))
    (dim : Dimension (globalWidth I b) n) (size : n≤32*(N I+1)^2) :
    (readTables H refs owners dim).bitOperations≤524000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  let A := N I+1
  let L := combinedWidth I b
  have one : 1≤A^2 := Nat.one_le_pow _ _ (by dsimp [A]; omega)
  change n≤32*A^2 at size
  have bound : n+1≤33*A^2 := by omega
  have square := Nat.pow_le_pow_left bound 2
  have power : (33*A^2)^2=1089*A^4 := by rw [Nat.mul_pow,←Nat.pow_mul]
  rw [power] at square
  have scaled := Nat.mul_le_mul_right (L^2) (Nat.mul_le_mul_left 480000000 square)
  have fixed := Nat.mul_le_mul_left 24 (global_fee_linear I b)
  have one4 : 1≤A^4 := Nat.one_le_pow _ _ (by dsimp [A]; omega)
  have fixed4 := Nat.mul_le_mul_right (L^2) (Nat.mul_le_mul_left 384000000 one4)
  have z := read_matrix_cost I b H refs.zero dim
  have u := read_matrix_cost I b H refs.one dim
  have p := read_matrix_cost I b H owners.zero dim
  have r := read_matrix_cost I b H owners.one dim
  dsimp only [readTables,A,L] at *
  simp only [Nat.mul_assoc,Nat.mul_one] at *
  omega

/-- Direct lookup of one attaining stored Code and its signed score. -/
def readLeaf {q n : Nat} (H : Heap q) (large : 12<2^q)
    (refs owners : Storage.Matrices q) (dim : Dimension q n) (one : Bool) (i j : Fin n) :
    BitWork (Option (Word q × Code × Int)) :=
  let score := readCell H (if one then refs.one else refs.zero) dim i j
  let owner := MatrixStore.readEncoded H (if one then owners.one else owners.zero) dim i j
  match score.value with
  | .infinity => ⟨none,score.bitOperations+owner.bitOperations+12*fee q⟩
  | .finite gain =>
    if owner.value.tag.val=1 then
      let node := readCodeNode H large owner.value.payload
      ⟨some (owner.value.payload,node.value.1,gain),
        score.bitOperations+owner.bitOperations+node.bitOperations+12*fee q⟩
    else ⟨none,score.bitOperations+owner.bitOperations+12*fee q⟩

theorem read_leaf_cost {q n : Nat} (H : Heap q) (large : 12<2^q)
    (refs owners : Storage.Matrices q) (dim : Dimension q n) (one : Bool) (i j : Fin n) :
    (readLeaf H large refs owners dim one i j).bitOperations≤48*fee q := by
  by_cases tag : (MatrixStore.readEncoded H (if one then owners.one else owners.zero) dim i j).value.tag.val=1 <;>
    cases score : (readCell H (if one then refs.one else refs.zero) dim i j).value <;>
    simp only [readLeaf,score,tag,if_true,if_false,read_cell_cost,MatrixStore.read_encoded_cost,read_node_cost] <;>
    omega

theorem owner_wire {q : Nat} (w : Wire q) (p : Word q)
    (eq : decodeWire w = .finite (Int.ofNat p.val)) : w.tag.val=1 ∧ w.payload=p := by
  unfold decodeWire at eq
  split at eq
  · contradiction
  · split at eq
    · rename_i _ tag
      injection eq with eq
      exact ⟨tag,Fin.ext (Int.ofNat.inj eq)⟩
    · injection eq with impossible
      exact Int.noConfusion impossible

theorem read_leaf_correct (I : Instance) (b : Nat) (c : Component) (pad neg : Bool)
    (H : Heap (globalWidth I b)) (refs owners : Storage.Matrices (globalWidth I b))
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length)
    (D P : Scatter.Matrices (Bridge.vertices I).length)
    (num : PairRep H refs dim D) (own : PairRep H owners dim P)
    (trail : Trail (globalWidth I b)) (valid : Owned I b c pad neg H trail D P)
    (one : Bool) (i j : Bridge.Index I) :
    match cell D one i j with
    | .infinity => (readLeaf H (global_large I b) refs owners dim one i j).value = none
    | .finite gain => ∃ p e,
      (readLeaf H (global_large I b) refs owners dim one i j).value = some (p,e,gain) ∧
      p.val<H.next ∧ (p,e)∈trail ∧ Bridge.Legal I c pad e ∧
      source I e=Bridge.decode I i ∧ target I e=Bridge.decode I j ∧
      resource e=units one ∧ Bridge.sign neg (weight I e)=gain := by
  have s : (readCell H (if one then refs.one else refs.zero) dim i j).value = cell D one i j := by
    cases one
    · exact read_cell_value H refs.zero dim D.zero num.zero i j
    · exact read_cell_value H refs.one dim D.one num.one i j
  let w := (MatrixStore.readEncoded H (if one then owners.one else owners.zero) dim i j).value
  have o : decodeWire w = cell P one i j := by
    cases one
    · exact MatrixStore.read_encoded_value H owners.zero dim P.zero own.zero i j
    · exact MatrixStore.read_encoded_value H owners.one dim P.one own.one i j
  have h := valid one i j
  cases score : cell D one i j with
  | infinity => simp only [readLeaf,s,score]
  | finite gain =>
    rw [score] at h
    obtain ⟨p,e,packet,next,eq,mem,rep,dec,legal,src,dst,res,weight⟩ := h
    have wire := owner_wire w p (o.trans eq)
    have r := read_node_value H (global_large I b) p packet next rep
    refine ⟨p,e,?_,rep.live,mem,legal,src,dst,res,weight⟩
    unfold readLeaf
    dsimp only
    rw [s,score]
    dsimp only [w] at wire
    simp only [wire.1,if_true,wire.2,r,dec]

end Ohlc.ProvenancePass
