import WitnessSchedule.Block
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
namespace Ohlc.WitnessSchedule
open Weighted Tropical Total Witness Storage Bit MatrixStore CanonicalArena WitnessConstruction

theorem schedule_span (n A : Nat) (positive : 0<A) (size : n≤32*A^2) :
    stepSpan n≤131*A^2 := by
  have ap := Nat.one_le_pow 2 A positive
  dsimp only [stepSpan]
  omega

theorem slot_bound (I : Instance) (t : Nat) (small : t≤I.params.K) :
    slots t+2≤3*(ceilLog2 (I.params.K+1)+1) := by
  have depth := PowerStore.depth_budget I t small
  dsimp only [slots]
  omega

theorem capacity_bound (I : Instance) (b : Nat) :
    14000*(N I+1)^4*(ceilLog2 (I.params.K+1)+1)<2^(globalWidth I b) := by
  let k := ceilLog2 (I.params.K+1)
  have kp : k+1≤2^k := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have a := Nat.pow_le_pow_left (count_power_bound I) 4
  have eq : (2^(countLog I))^4=2^(4*countLog I) := by rw [←Nat.pow_mul]; congr 1; omega
  rw [eq] at a
  have mul := Nat.mul_le_mul (Nat.mul_le_mul (show 14000≤16384 by decide) a) kp
  have norm : (16384*2^(4*countLog I))*2^k=2^(4*countLog I+k+14) := by
    rw [Nat.pow_add,Nat.pow_add]
    change (16384*2^(4*countLog I))*2^k=(2^(4*countLog I)*2^k)*16384
    ac_rfl
  rw [norm] at mul
  have step := Nat.pow_lt_pow_right (by decide : 1<2) (show 4*countLog I+k+14<4*countLog I+k+15 by omega)
  have exp : 4*countLog I+k+15≤globalWidth I b := by dsimp only [globalWidth,combinedWidth,k]; omega
  exact Nat.lt_of_le_of_lt mul (Nat.lt_of_lt_of_le step (Nat.pow_le_pow_right (by decide : 0<2) exp))

theorem total_room (I : Instance) (b n t next : Nat) (small : t≤I.params.K)
    (size : n≤32*(N I+1)^2) (heap : next≤12600*(N I+1)^4+1) :
    next+(slots t+2)*stepSpan n<2^(globalWidth I b) := by
  let A := N I+1
  let k := ceilLog2 (I.params.K+1)
  have pos : 0<A := by dsimp only [A]; omega
  have ap : 1≤A^4 := Nat.one_le_pow 4 A pos
  have mono : A^2≤A^4 := Nat.pow_le_pow_right pos (by decide)
  have sm := Nat.mul_le_mul (slot_bound I t small) (schedule_span n A pos size)
  change (slots t+2)*stepSpan n≤3*(k+1)*(131*A^2) at sm
  have sm' : (slots t+2)*stepSpan n≤393*A^4*(k+1) := by
    have rise := Nat.mul_le_mul_left (3*(k+1)*131) mono
    calc
      _≤3*(k+1)*(131*A^2) := sm
      _=(3*(k+1)*131)*A^2 := by ac_rfl
      _≤(3*(k+1)*131)*A^4 := rise
      _=393*A^4*(k+1) := by rw [show (393:Nat)=3*131 by decide]; ac_rfl
  have up : next≤12601*A^4 := by change next≤12600*A^4+1 at heap; omega
  have up' := Nat.mul_le_mul_left (12601*A^4) (show 1≤k+1 by omega)
  rw [Nat.mul_one] at up'
  have calc0 : next+(slots t+2)*stepSpan n≤(12601*A^4)*(k+1)+(393*A^4)*(k+1) :=
    Nat.add_le_add (Nat.le_trans up up') sm'
  rw [←Nat.add_mul,←Nat.add_mul] at calc0
  exact Nat.lt_of_le_of_lt (Nat.le_trans calc0
    (Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul_right (A^4) (by decide : 12601+393≤14000))))
    (capacity_bound I b)

theorem cubic_size (n A : Nat) (pos : 0<A) (size : n≤32*A^2) :
    (n+1)^3≤35937*A^6 := by
  have base : n+1≤33*A^2 := by
    have hp := Nat.one_le_pow 2 A pos
    omega
  have cube := Nat.pow_le_pow_left base 3
  rw [Nat.mul_pow,←Nat.pow_mul] at cube
  exact cube

theorem total_query_charge (I : Instance) (b n t z tail : Nat) (small : t≤I.params.K)
    (size : n≤32*(N I+1)^2) (baseCharge : z≤53000000000000000*(N I+1)^6*(combinedWidth I b)^2)
    (rest : tail≤(slots t+2)*powerFee n (globalWidth I b)) :
    z+tail+256*fee (globalWidth I b)≤
      100000000000000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1)*(combinedWidth I b)^2 := by
  let A := N I+1
  let k := ceilLog2 (I.params.K+1)
  let L := combinedWidth I b
  have pos : 0<A := by dsimp only [A]; omega
  have ap : 1≤A^6 := Nat.one_le_pow 6 A pos
  have cube := cubic_size n A pos size
  have depth : slots t+2≤3*(k+1) := slot_bound I t small
  have f : fee (globalWidth I b)≤16000000*L^2 := global_fee_linear I b
  have scale := Nat.mul_le_mul depth (Nat.mul_le_mul (Nat.mul_le_mul_left 600 cube) f)
  have ub : tail≤1034985600000000*A^6*(k+1)*L^2 := by
    apply Nat.le_trans rest
    dsimp only [powerFee]
    apply Nat.le_trans scale
    calc
      _=(3*600*35937*16000000)*(A^6*(k+1))*L^2 := by ac_rfl
      _≤1034985600000000*A^6*(k+1)*L^2 := by
        rw [show (3*600*35937*16000000:Nat)=1034985600000000 by decide]
        exact Nat.le_of_eq (by ac_rfl)
  have f' := Nat.mul_le_mul_left 256 f
  have rise : L^2≤A^6*(k+1)*L^2 := by
    have a := Nat.mul_le_mul ap (show 1≤k+1 by omega)
    exact Nat.le_trans (by simp : L^2≤1*1*L^2) (Nat.mul_le_mul_right _ a)
  have ff : 256*fee (globalWidth I b)≤4096000000*(A^6*(k+1)*L^2) := by
    calc
      _≤256*(16000000*L^2) := f'
      _=4096000000*L^2 := by rw [←Nat.mul_assoc, show (256*16000000:Nat)=4096000000 by decide]
      _≤_ := Nat.mul_le_mul_left 4096000000 rise
  have zz : z≤53000000000000000*(A^6*(k+1)*L^2) := by
    apply Nat.le_trans baseCharge
    have a := Nat.mul_le_mul_right (L^2) (Nat.mul_le_mul_left (A^6) (show 1≤k+1 by omega))
    simpa only [Nat.mul_one,Nat.mul_assoc] using Nat.mul_le_mul_left 53000000000000000 a
  change z+tail+256*fee (globalWidth I b)≤100000000000000000*A^6*(k+1)*L^2
  rw [Nat.mul_assoc (100000000000000000*A^6), Nat.mul_assoc 100000000000000000, ←Nat.mul_assoc (A^6)]
  have ub' : tail≤1034985600000000*(A^6*(k+1)*L^2) := by
    rw [Nat.mul_assoc (1034985600000000*A^6), Nat.mul_assoc 1034985600000000, ←Nat.mul_assoc (A^6)] at ub
    exact ub
  omega

end Ohlc.WitnessSchedule
