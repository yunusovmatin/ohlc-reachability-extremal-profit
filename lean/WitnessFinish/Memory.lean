import WitnessFinish.Ten
set_option autoImplicit false
namespace Ohlc.WitnessFinish
open Storage Bit Weighted Tropical Total WitnessSchedule MatrixStore
open TenStore (Ten map sum get componentAt signAt)

theorem step_words_bound (n A : Nat) (pos : 0<A) (h : n≤32*A^2) : stepWords n≤19616*A^4 := by
  have ap := Nat.one_le_pow 2 A pos
  have a4 := Nat.one_le_pow 4 A pos
  have nr : n+1≤33*A^2 := by omega
  have sq := Nat.pow_le_pow_left nr 2
  rw [Nat.mul_pow,←Nat.pow_mul] at sq
  change (n+1)^2≤1089*A^4 at sq
  have fp := PowerStore.footprint_bound n
  dsimp only [stepWords]
  omega

theorem arena_words_bound (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
    (get (runArenas I b fit) i).heap.allocatedWords≤600000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1) := by
  let A := N I+1
  let k := ceilLog2 (I.params.K+1)
  let n := (Bridge.vertices I).length
  let t := budget I.params (componentAt i)
  rw [run_arenas_at]
  have words := (actual_one_root I b fit (componentAt i) true (signAt i)).words
  change (runOne I b fit (componentAt i) true (signAt i)).heap.allocatedWords≤500000*A^6+14+(slots t+2)*stepWords n at words
  have pos : 0<A := by dsimp only [A]; omega
  have size : n≤32*A^2 := CanonicalArena.canonical_size I
  have rise : A^4≤A^6 := Nat.pow_le_pow_right pos (by decide)
  have cap := Nat.mul_le_mul (slot_bound I t (budget_le_quota I.params (componentAt i))) (step_words_bound n A pos size)
  have eq : 3*(k+1)*(19616*A^4)=58848*A^4*(k+1) := by
    rw [←show (3*19616:Nat)=58848 by decide]
    ac_rfl
  rw [eq] at cap
  have incr := Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul_left 58848 rise)
  have rem := Nat.le_trans cap incr
  have one := Nat.one_le_pow 6 A pos
  have lift := Nat.mul_le_mul_left (500014*A^6) (show 1≤k+1 by omega)
  rw [Nat.mul_one] at lift
  have small : (500014*A^6)*(k+1)+(58848*A^6)*(k+1)≤600000*A^6*(k+1) := by
    rw [←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right (k+1) (Nat.mul_le_mul_right (A^6) (by decide))
  exact Nat.le_trans (Nat.le_trans words (by omega)) small

theorem words_capacity (I : Instance) (b : Nat) :
    7000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1)<2^(globalWidth I b) := by
  let k:=ceilLog2 (I.params.K+1)
  have kp : k+1≤2^k:=Nat.succ_le_of_lt Nat.lt_two_pow_self
  have a:=Nat.pow_le_pow_left (count_power_bound I) 6
  have eq : (2^(countLog I))^6=2^(6*countLog I):=by rw [←Nat.pow_mul];congr 1;omega
  rw [eq] at a
  have mul:=Nat.mul_le_mul (Nat.mul_le_mul (show 7000000≤8388608 by decide) a) kp
  have norm : (8388608*2^(6*countLog I))*2^k=2^(6*countLog I+k+23):=by
    rw [Nat.pow_add,Nat.pow_add]
    change (8388608*2^(6*countLog I))*2^k=(2^(6*countLog I)*2^k)*8388608
    ac_rfl
  rw [norm] at mul
  have step:=Nat.pow_lt_pow_right (by decide : 1<2) (show 6*countLog I+k+23<6*countLog I+k+24 by omega)
  have exp : 6*countLog I+k+24≤globalWidth I b:=by dsimp only [globalWidth,combinedWidth,k];omega
  exact Nat.lt_of_le_of_lt mul (Nat.lt_of_lt_of_le step (Nat.pow_le_pow_right (by decide : 0<2) exp))

theorem combined_words_bound (I : Instance) (b : Nat) (fit : InputFits I b) :
    sum (map (fun a => a.heap.allocatedWords) (runArenas I b fit))+47≤
      7000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1) := by
  let X := (N I+1)^6*(ceilLog2 (I.params.K+1)+1)
  have xp : 1≤X := Nat.mul_le_mul (Nat.one_le_pow 6 (N I+1) (by omega)) (by omega : 1≤ceilLog2 (I.params.K+1)+1)
  have h := TenStore.sum_bound (map (fun a => a.heap.allocatedWords) (runArenas I b fit)) (600000*X) (fun i => by
    rw [TenStore.get_map]
    simpa only [X,Nat.mul_assoc] using arena_words_bound I b fit i)
  simp only [Nat.mul_assoc] at h
  change _≤7000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1)
  rw [Nat.mul_assoc]
  change _≤7000000*X
  omega

end Ohlc.WitnessFinish
