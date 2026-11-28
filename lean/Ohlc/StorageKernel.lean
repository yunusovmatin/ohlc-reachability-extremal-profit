import Ohlc.StorageGraphCorrespondence

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Storage
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit

theorem matrix_transfer_polynomial (I : Instance) (b n : Nat) (size : n≤32*(N I+1)^2)
    (ts : List (Transfer (globalWidth I b) n)) (count : ts.length≤1401*(N I+1)^3)
    (H : Heap (globalWidth I b)) (p : Matrices (globalWidth I b))
    (room : H.next+2*ts.length<2^(globalWidth I b)) :
    (run (global_dimension I b n size) ts H p room).bitOperations≤
      20000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  let A := N I+1
  have pos : 1≤A^2 := Nat.one_le_pow _ _ (by dsimp only [A]; omega)
  have up : A^2≤A^5 := Nat.pow_le_pow_right (by dsimp only [A]; omega) (by decide : 2≤5)
  have linear : 24*n+56≤824*A^2 := by dsimp only [A] at pos ⊢; omega
  have prod := Nat.mul_le_mul count linear
  have eq : (1401*A^3)*(824*A^2)=1154424*A^5 := by
    rw [show 5=3+2 from rfl,Nat.pow_add]
    simp only [Nat.mul_assoc,Nat.mul_left_comm (A^3) 824 (A^2)]
    omega
  change ts.length*(24*n+56)≤(1401*A^3)*(824*A^2) at prod
  rw [eq] at prod
  have factor : ts.length*(24*n+56)+1≤1200000*A^5 := by
    change n≤32*A^2 at size
    omega
  have whole := Nat.mul_le_mul factor (global_fee_linear I b)
  have coeff : (1200000*A^5)*(16000000*(combinedWidth I b)^2)=
      19200000000000*A^5*(combinedWidth I b)^2 := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm (A^5) 16000000 ((combinedWidth I b)^2)]
    omega
  rw [coeff] at whole
  have raw := run_cost (global_dimension I b n size) ts H p room
  have loosen := Nat.mul_le_mul_right (A^5*(combinedWidth I b)^2)
    (show 19200000000000≤20000000000000 by decide)
  simp only [Nat.mul_assoc] at whole ⊢
  exact Nat.le_trans raw (Nat.le_trans whole (by simpa only [Nat.mul_assoc] using loosen))

theorem rank_packing_polynomial (I : Instance) (b : Nat)
    (H : Heap (globalWidth I b)) (large : 4<2^(globalWidth I b))
    (xs : List Nat) (fit : ∀x∈xs,x<2^(globalWidth I b))
    (space : xs.length+2<2^(globalWidth I b)) (room : H.next+2<2^(globalWidth I b))
    (size : xs.length≤32*(N I+1)^2) :
    (Storage.packRanks H large xs fit space room).bitOperations≤
      400000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  let A := N I+1
  have one : 1≤A^2 := Nat.one_le_pow _ _ (by dsimp only [A]; omega)
  have length : xs.length+1≤33*A^2 := by change xs.length≤32*A^2 at size; omega
  have square := Nat.pow_le_pow_left length 2
  have factor : 20*(xs.length+1)^2≤22000*A^4 := by
    have eq : (33*A^2)^2=1089*A^4 := by
      rw [Nat.mul_pow,←Nat.pow_mul]
    rw [eq] at square
    omega
  have scaled := Nat.mul_le_mul factor (global_fee_linear I b)
  have raw := pack_ranks_cost H large xs fit space room
  have eq : (22000*A^4)*(16000000*(combinedWidth I b)^2)=
      352000000000*A^4*(combinedWidth I b)^2 := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm (A^4) 16000000 ((combinedWidth I b)^2)]
    omega
  rw [eq] at scaled
  have loosen := Nat.mul_le_mul_right (A^4*(combinedWidth I b)^2)
    (show 352000000000≤400000000000 by decide)
  exact Nat.le_trans raw (Nat.le_trans scaled (by simpa only [Nat.mul_assoc] using loosen))

theorem matrix_cursor_capacity (I : Instance) (b : Nat) (m : Nat)
    (count : m≤1401*(N I+1)^3) : 4+2*m<2^(globalWidth I b) := by
  have cap := global_cubic_capacity I b
  have pos : 1≤(N I+1)^3 := Nat.one_le_pow _ _ (by omega)
  omega

theorem corrected_segmented_address_regression :
    let a : Address 64 := ⟨⟨2,by decide⟩,⟨2147696645,by decide⟩⟩
    decodeAddress 64 (encodeAddress a).1 (encodeAddress a).2=some a ∧
      (encodeAddress a).2≥2^31 := by
  constructor
  · exact decode_encode_address _
  · decide

end Storage
end Ohlc
