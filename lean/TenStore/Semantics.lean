import PowerStore
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore PowerStore

theorem envelope_fits (I : Instance) (b : Nat) (w : Weight) (bound : Bounded (matrixEnvelope I b) w) : Fits (globalWidth I b) w := by
 have data:=NumericalBit.envelope_data I b
 change natWidth (2*matrixEnvelope I b)+2≤globalWidth I b at data
 have mag:=nat_magnitude (2*matrixEnvelope I b)
 have grow:=Nat.pow_le_pow_right (by decide : 0<2) (show natWidth (2*matrixEnvelope I b)≤globalWidth I b by omega)
 cases w with
 | infinity=>trivial
 | finite z=>change z.natAbs≤matrixEnvelope I b at bound;change z.natAbs<2^(globalWidth I b);omega

theorem raw_scalar_fits (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 Fits (globalWidth I b) (actualNumerical I b fit c neg).value := by
 have h:=actual_scalar_magnitude I b fit (buildCache I).value c neg (budget I.params c) (budget_le_quota I.params c)
 rw [scalar_work_value] at h
 rw [←(actual_numerical_basic I b fit c neg).1] at h
 exact envelope_fits I b _ h

theorem negate_fits {q : Nat} (w : Weight) (fit : Fits q w) : Fits q (negate w) := by
 cases w with
 | infinity=>trivial
 | finite z=>simpa only [negate,Fits,Int.natAbs_neg] using fit

theorem normalise_fits {q : Nat} (neg : Bool) (w : Weight) (fit : Fits q w) : Fits q (normalise q neg w).value := by
 rw [normalise_value];cases neg
 · exact fit
 · exact negate_fits w fit

theorem query_scalar_reference (I : Instance) (c : Component) (neg : Bool) :
 (if neg then negate (preparedScalar I c (queryPreparation I (buildCache I).value c true neg).value (budget I.params c))
  else preparedScalar I c (queryPreparation I (buildCache I).value c true neg).value (budget I.params c))=
 (if neg then Preparation.componentMaximum I (buildCache I).value c else Preparation.componentMinimum I (buildCache I).value c) := by
 cases neg <;> rw [query_preparation_scalar] <;> simp only [Bool.false_eq_true,if_false,if_true,vertices_work_value]
 · rfl
 · rfl

def componentValue (I : Instance) (c : Component) (neg : Bool) : Weight:=
 if neg then Preparation.componentMaximum I (buildCache I).value c else Preparation.componentMinimum I (buildCache I).value c

theorem signed_scalar_reference (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (normalise (globalWidth I b) neg (actualNumerical I b fit c neg).value).value=componentValue I c neg := by
 rw [normalise_value,(actual_numerical_basic I b fit c neg).1]
 exact query_scalar_reference I c neg
end Ohlc.TenStore
