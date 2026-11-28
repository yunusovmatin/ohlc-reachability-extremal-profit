import Milestone1.ActualCore

set_option autoImplicit false
namespace Ohlc
namespace NumericalBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit

abbrev WireMatrix (q n : Nat) := Vector (Vector (Storage.Wire q) n) n

def decode {q n : Nat} (D : WireMatrix q n) : Dense n :=
  Vector.ofFn (fun i=>Vector.ofFn (fun j=>Storage.decodeWire D[i.val][j.val]))

def encode {n : Nat} (q : Nat) (large : 2<2^q) (D : Dense n)
    (fits : ∀i j : Fin n,Storage.Fits q (entries D i j)) : WireMatrix q n :=
  Vector.ofFn (fun i=>Vector.ofFn (fun j=>Storage.encodeWeight q large (entries D i j) (fits i j)))

theorem decode_encode {n : Nat} (q : Nat) (large : 2<2^q) (D : Dense n)
    (fits : ∀i j : Fin n,Storage.Fits q (entries D i j)) : decode (encode q large D fits)=D := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp [decode,encode,Storage.decode_encode_weight,entries]

theorem intermediate_fits (I : Instance) (b : Nat) {n : Nat} (D : Dense n)
    (bounded : MatrixBound (2*matrixEnvelope I b) D) :
    ∀i j : Fin n,Storage.Fits (width I b) (entries D i j) := by
  intro i j
  cases w : entries D i j with
  | infinity => trivial
  | finite z =>
    have h:=bounded i j
    rw [w] at h
    have data:=envelope_data I b
    have abs : z.natAbs<2^(natWidth (2*matrixEnvelope I b)):=
      Nat.lt_of_le_of_lt h (nat_magnitude _)
    have grow:=Nat.pow_le_pow_right (by decide : 0<2)
      (show natWidth (2*matrixEnvelope I b)≤width I b by omega)
    exact Nat.lt_of_lt_of_le abs grow

def encodeStage (I : Instance) (b : Nat) {n : Nat} (D : Dense n)
    (bounded : MatrixBound (2*matrixEnvelope I b) D) : WireMatrix (width I b) n :=
  encode (width I b) (Nat.lt_trans (by decide : 2<12) (Arena.global_large I b)) D
    (intermediate_fits I b D bounded)

theorem stage_roundtrip (I : Instance) (b : Nat) {n : Nat} (D : Dense n)
    (bounded : MatrixBound (2*matrixEnvelope I b) D) :
    decode (encodeStage I b D bounded)=D := decode_encode _ _ _ _

/-- One dense matrix: three header words; n row references; each row has two
    header words and n two-word tagged weights. This is a local layout, not a
    bound on all simultaneously or cumulatively allocated evaluator objects. -/
def slots (n : Nat) : Nat:=3+n+n*(2+2*n)

theorem slots_bound (n : Nat) : slots n≤9*(n+1)^2 := by
  unfold slots
  grind

def rowBase (n i : Nat) : Nat:=3+n+i*(2+2*n)
def cellOffset (n i j : Nat) : Nat:=rowBase n i+2+2*j

theorem cell_within_layout (n : Nat) (i j : Fin n) :
    cellOffset n i.val j.val+1<slots n := by
  have scaled:=Nat.mul_le_mul_right (2+2*n) (show i.val+1≤n by omega)
  have rowFit : 2+2*j.val+1<2+2*n:=by omega
  unfold cellOffset rowBase slots
  rw [Nat.add_mul,Nat.one_mul] at scaled
  omega

theorem one_matrix_capacity (I : Instance) (b : Nat) : slots (graphSize I)<2^(width I b) := by
  have dim:=graph_size_width_power I
  have squared:=Nat.pow_le_pow_left dim 2
  rw [←Nat.pow_mul] at squared
  have scaled:=Nat.mul_le_mul_left 16 squared
  have rhs : 16*2^((2*countLog I+6)*2)=2^(4*countLog I+16):=by
    rw [show 4*countLog I+16=(2*countLog I+6)*2+4 by omega,Nat.pow_add]
    change 16*2^((2*countLog I+6)*2)=2^((2*countLog I+6)*2)*16
    ac_rfl
  rw [rhs] at scaled
  have s:=slots_bound (graphSize I)
  have minor:=Nat.mul_le_mul_right ((graphSize I+1)^2) (show 9≤16 by decide)
  have oneMore : slots (graphSize I)<2^(4*countLog I+17):=by
    have positive:=Nat.two_pow_pos (4*countLog I+16)
    have step:=Nat.pow_succ 2 (4*countLog I+16)
    have eq : 4*countLog I+17=(4*countLog I+16)+1:=by omega
    rw [eq,step]
    omega
  have exponent : 4*countLog I+17≤width I b:=by
    dsimp only [width,Storage.globalWidth,combinedWidth]
    omega
  exact Nat.lt_of_lt_of_le oneMore (Nat.pow_le_pow_right (by decide : 0<2) exponent)

theorem actual_adjacency_encoding (I : Instance) (b : Nat) (fit : InputFits I b)
    (C : Cache I) (c : Component) (neg : Bool) :
    let p:=(queryPreparation I C c true neg).value
    ∃A U : WireMatrix (width I b) p.vertices.length,
      decode A=p.matrices.zero ∧ decode U=p.matrices.one := by
  dsimp only
  let p:=(queryPreparation I C c true neg).value
  have h:=actual_query_adjacencies I b fit C c neg
  have stage:=actual_matrix_stages I b fit C c neg
  have envelopeEq:=stage_envelope_actual I b c p
  have E : MatrixBound (matrixEnvelope I b) p.matrices.zero ∧
      MatrixBound (matrixEnvelope I b) p.matrices.one:=by
    have a : MatrixBound (stageEnvelope p.vertices.length I.params.K (3*2^b)) p.matrices.zero:=stage.1
    have u : MatrixBound (stageEnvelope p.vertices.length I.params.K (3*2^b)) p.matrices.one:=stage.2.1
    rw [envelopeEq] at a u
    exact ⟨a,u⟩
  have A:=matrix_bound_mono (show matrixEnvelope I b≤2*matrixEnvelope I b by omega) E.1
  have U:=matrix_bound_mono (show matrixEnvelope I b≤2*matrixEnvelope I b by omega) E.2
  exact ⟨encodeStage I b _ A,encodeStage I b _ U,stage_roundtrip I b _ A,stage_roundtrip I b _ U⟩

end NumericalBit
end Ohlc
