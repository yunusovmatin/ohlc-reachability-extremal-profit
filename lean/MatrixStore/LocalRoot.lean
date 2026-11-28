import MatrixStore.Product

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace MatrixStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- LOCAL product root only. The caller must establish its source representations,
    intermediate weight bounds and cumulative allocation room. It is not A2. -/
theorem stored_product_root {q n r s : Nat} (H : Heap q) (large : 12<2^q)
    (a b : Word q) (dim : Dimension q n) (A B : Dense n)
    (arep : MatrixRep H a dim A) (brep : MatrixRep H b dim B)
    (ha : MatrixBound r A) (hb : MatrixBound s B) (small : r+s<2^q)
    (room : H.next+2*n+1<2^q) :
    let fit:=product_fits_from_bounds H a b dim A B arep brep ha hb small
    let out:=MatrixStore.product H large a b dim room fit
    MatrixRep out.heap out.value dim (NumericalBit.product q A B).value ∧
    Extension H out.heap ∧ out.heap.next=H.next+2*n+1 ∧ out.heap.next<2^q ∧
    out.heap.allocatedWords=H.allocatedWords+n*(2*n+6)+n+2 ∧
    out.bitOperations≤200*(n+1)^3*fee q := by
  let fit:=product_fits_from_bounds H a b dim A B arep brep ha hb small
  exact ⟨product_rep H large a b dim room fit A B arep brep,
    product_extension H large a b dim room fit,product_next H large a b dim room fit,
    by rw [product_next];exact room,
    product_words H large a b dim room fit,product_cost H large a b dim room fit⟩

theorem local_product_input_scale (I : Instance) (b n : Nat) (size : n≤32*(N I+1)^2)
    (H : Heap (globalWidth I b)) (a d : Word (globalWidth I b)) (dim : Dimension (globalWidth I b) n)
    (room : H.next+2*n+1<2^(globalWidth I b))
    (fits : ∀i j,Fits (globalWidth I b) (dot H a d dim i j n (Nat.le_refl _)).value) :
    (MatrixStore.product H (global_large I b) a d dim room fits).bitOperations≤
      200000000000000*(N I+1)^6*(combinedWidth I b)^2 := by
  have old:=product_cost H (global_large I b) a d dim room fits
  have one : 1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
  have inc : n+1≤33*(N I+1)^2:=by omega
  have cube:=Nat.pow_le_pow_left inc 3
  have eq : (33*(N I+1)^2)^3=35937*(N I+1)^6:=by rw [Nat.mul_pow,←Nat.pow_mul]
  rw [eq] at cube
  have both:=Nat.mul_le_mul (Nat.mul_le_mul_left 200 cube) (global_fee_linear I b)
  have norm : (200*(35937*(N I+1)^6))*(16000000*(combinedWidth I b)^2)=
      114998400000000*(N I+1)^6*(combinedWidth I b)^2:=by
    calc
      _=(200*35937*16000000)*(N I+1)^6*(combinedWidth I b)^2:=by ac_rfl
      _=_:=rfl
  rw [norm] at both
  have loosen:=Nat.mul_le_mul_right ((N I+1)^6*(combinedWidth I b)^2)
    (show 114998400000000≤200000000000000 by decide)
  simp only [Nat.mul_assoc] at old both loosen ⊢
  omega

end MatrixStore
end Ohlc
