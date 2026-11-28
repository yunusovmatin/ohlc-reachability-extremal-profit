import WitnessSchedule.PowerStages
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
namespace Ohlc.WitnessSchedule
open Weighted Tropical Efficient Witness Storage Bit MatrixStore
attribute [local irreducible] powerIdentity powerFinish

/-- Exact half/square/odd schedule. Typed pools and roots occur in proof
    indices. The executable transitions consume only word-backed handles. -/
def powerRun {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (dir : Directory q) (base : RootWords q) (t : Nat)
    (p : Pool n) (r : Roots n) (M : Nat)
    (pd : DirRep H large sp dim dir p) (br : RootRep H dim base r) (one : r.count=1)
    (bound : MatrixBound M r.matrix) (data : t*M<2^q) (tw : t<2^q)
    (room : H.next+slots t*stepSpan n<2^q) :
    RunResult H large sp dim (Witness.power p r t) (t*M) (slots t) := by
  if nz : t=0 then
    exact powerIdentity H large sp dim dir base t p r M pd br one bound data tw nz room
  else
    let cut := splitBits t
    let m := cut.value.1
    have mlt : m<t := Nat.div_lt_self (by omega) (by decide)
    have md : m*M<2^q := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right M (Nat.le_of_lt mlt)) data
    let half := powerRun H large sp dim dir base m p r M pd br one bound md (Nat.lt_trans mlt tw)
      (half_room q n t H.next nz room)
    exact powerFinish H large sp dim dir base t p r M pd br one bound data tw nz cut rfl half room
termination_by t
decreasing_by exact mlt

end Ohlc.WitnessSchedule
