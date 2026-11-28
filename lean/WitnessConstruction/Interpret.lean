import WitnessConstruction.Boundary
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Ohlc.WitnessConstruction
open Weighted Tropical Efficient Witness Storage Bit Arena CanonicalArena WitnessIntegration

def OwnerPayload {q n : Nat} (H : Heap q) (large : 12<2^q) (D P : Scatter.Matrices n) : Prop :=
  ∀ (i j : Fin n) (w : Int), entries D.zero i j=.finite w →
    ∃ p packet tail, entries P.zero i j=.finite (Int.ofNat p.val) ∧ NodeRep H p large packet tail

theorem payload_frame {q n : Nat} {H J : Heap q} (ext : Extension H J)
    (large : 12<2^q) (D P : Scatter.Matrices n) (h : OwnerPayload H large D P) :
    OwnerPayload J large D P := by
  intro i j w finite
  obtain ⟨p,packet,tail,wire,node⟩ := h i j w finite
  exact ⟨p,packet,tail,wire,node_rep_extension ext p large packet tail node⟩

theorem zero_read_same {q n : Nat} {H J : Heap q} (ext : Extension H J)
    (large : 12<2^q) (dim : Dimension q n)
    (x y a z : Storage.Matrices q) (D P : Scatter.Matrices n)
    (nx : PairRep H x dim D) (na : PairRep H a dim P)
    (ny : PairRep J y dim D) (nz : PairRep J z dim P)
    (owned : OwnerPayload H large D P) (i j : Fin n) :
    (ProvenancePass.readLeaf J large y z dim false i j).value=
      (ProvenancePass.readLeaf H large x a dim false i j).value := by
  have oldScore := read_cell_value H x.zero dim D.zero nx.zero i j
  have newScore := read_cell_value J y.zero dim D.zero ny.zero i j
  have oldOwner := MatrixStore.read_encoded_value H a.zero dim P.zero na.zero i j
  have newOwner := MatrixStore.read_encoded_value J z.zero dim P.zero nz.zero i j
  unfold ProvenancePass.readLeaf
  simp only [Bool.false_eq_true,if_false,oldScore,newScore]
  cases score : entries D.zero i j with
  | infinity => rfl
  | finite w =>
    obtain ⟨p,packet,tail,wire,node⟩ := owned i j w score
    have h0 := ProvenancePass.owner_wire _ p (oldOwner.trans wire)
    have h1 := ProvenancePass.owner_wire _ p (newOwner.trans wire)
    have c0 := read_node_value H large p packet tail node
    have c1 := read_node_value J large p packet tail (node_rep_extension ext p large packet tail node)
    simp only [h0.1,h0.2,h1.1,h1.2,if_true,c0,c1]

theorem stored_zero_exact {q n : Nat} {H J : Heap q} (ext : Extension H J)
    (large : 12<2^q) (space : 14<2^q)
    (dim : Dimension q n) (ptr : Word q) (x a : Storage.Matrices q) (D P : Scatter.Matrices n)
    (nx : PairRep H x dim D) (na : PairRep H a dim P) (owned : OwnerPayload H large D P)
    (ny : let f := (MatrixStore.loadPrepared J ptr space).value; PairRep J ⟨f.zero,f.one⟩ dim D)
    (nz : let f := (MatrixStore.loadPrepared J ptr space).value; PairRep J ⟨f.index,f.cache⟩ dim P)
    (i j : Fin n) :
    (readZeroEdge J large space ptr dim i j).value=
      (ProvenancePass.readLeaf H large x a dim false i j).value.map (fun (_,e,w) => ⟨i,j,0,w,.edge e⟩) := by
  unfold readZeroEdge
  dsimp only
  rw [zero_read_same ext large dim x _ a _ D P nx na ny nz owned]

end Ohlc.WitnessConstruction

