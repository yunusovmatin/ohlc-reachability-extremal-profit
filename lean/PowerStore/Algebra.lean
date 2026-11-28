import PowerStore.Base
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore

theorem count_room_half (n t cursor cap : Nat) (nz : t≠0) (room : cursor+powerNodes n t<cap) :
 cursor+powerNodes n (t/2)<cap := by
 have eq:=count_step t nz
 dsimp only [powerNodes] at room ⊢
 rw [eq,Nat.add_mul] at room;omega

theorem count_room_square (n t cursor current cap : Nat) (nz : t≠0)
 (before : current≤cursor+powerNodes n (t/2)) (room : cursor+powerNodes n t<cap) : current+2*n+1<cap := by
 have eq:=count_step t nz
 dsimp only [powerNodes] at room before
 rw [eq,Nat.add_mul] at room
 dsimp only [stride] at room before
 omega

theorem count_room_odd (n t cursor current afterSquare cap : Nat) (nz : t≠0)
 (before : current≤cursor+powerNodes n (t/2)) (square : afterSquare=current+stride n)
 (room : cursor+powerNodes n t<cap) : afterSquare+2*n+1<cap := by
 have eq:=count_step t nz
 dsimp only [powerNodes] at room before
 rw [eq,Nat.add_mul] at room
 dsimp only [stride] at room before square
 omega

theorem count_finish (n t cursor current afterSquare afterOdd : Nat) (nz : t≠0)
 (before : current≤cursor+powerNodes n (t/2)) (square : afterSquare=current+stride n)
 (odd : afterOdd=afterSquare+stride n) :
 afterSquare≤cursor+powerNodes n t ∧ afterOdd≤cursor+powerNodes n t := by
 have eq:=count_step t nz
 dsimp only [powerNodes] at before ⊢
 rw [eq,Nat.add_mul]
 omega

theorem words_finish (n t cursor current afterSquare afterOdd : Nat) (nz : t≠0)
 (before : current≤cursor+powerWords n (t/2)) (square : afterSquare=current+footprint n)
 (odd : afterOdd=afterSquare+footprint n) :
 afterSquare≤cursor+powerWords n t ∧ afterOdd≤cursor+powerWords n t := by
 have eq:=count_step t nz
 dsimp only [powerWords] at before ⊢
 rw [eq,Nat.add_mul]
 omega

theorem square_count (t M : Nat) : (t/2)*M+(t/2)*M≤(t+1)*M := by
 have h:=Nat.mul_le_mul_right M (show t/2+t/2≤t+1 by omega)
 simpa only [Nat.add_mul] using h

theorem odd_count (t M : Nat) : (t/2)*M+(t/2)*M+M≤(t+1)*M := by
 have h:=Nat.mul_le_mul_right M (show t/2+t/2+1≤t+1 by omega)
 simpa only [Nat.add_mul,Nat.one_mul] using h

theorem even_count_eq (t M : Nat) (even : t%2=0) : (t/2)*M+(t/2)*M=t*M := by
 have eq : t/2+t/2=t:=by omega
 rw [←Nat.add_mul,eq]

theorem odd_count_eq (t M : Nat) (odd : t%2≠0) : (t/2)*M+(t/2)*M+M=t*M := by
 have eq : t/2+t/2+1=t:=by omega
 calc
  _=(t/2+t/2+1)*M:=by simp only [Nat.add_mul,Nat.one_mul]
  _=_:=by rw [eq]

theorem power_charge_step (n t F H S O C : Nat) (nz : t≠0)
 (h : H≤1024*(n+1)^3*(binaryDepth (t/2)+1)*F)
 (s : S≤200*(n+1)^3*F) (o : O≤200*(n+1)^3*F) (c : C≤10*F) :
 H+S+O+C+16*F≤1024*(n+1)^3*(binaryDepth t+1)*F := by
 rw [binary_depth_step t nz]
 have one:=Nat.one_le_pow 3 (n+1) (by omega)
 have scaled:=Nat.mul_le_mul_left (26*F) one
 simp only [Nat.mul_one] at scaled
 simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at h s o ⊢
 grind
end Ohlc.PowerStore
