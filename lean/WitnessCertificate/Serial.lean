import WitnessCertificate.WorldCost
set_option autoImplicit false
set_option maxRecDepth 8192
set_option cleanup.letToHave false
namespace Ohlc.WitnessCertificate
open Storage Bit Arena Weighted Tropical Total WitnessFinish WitnessSchedule
attribute [local irreducible] construct wordsWork materialise

def wordLength {w : Nat} : List (Word w) → BitWork Nat
  | [] => ⟨0,4*fee w⟩
  | _::xs =>
    let r := wordLength xs
    ⟨r.value+1,r.bitOperations+8*fee w⟩

theorem word_length_value {w : Nat} (ws : List (Word w)) : (wordLength ws).value=ws.length := by
  induction ws <;> simp_all [wordLength]

theorem word_length_charge {w : Nat} (ws : List (Word w)) :
    (wordLength ws).bitOperations=(8*ws.length+4)*fee w := by
  induction ws with
  | nil => simp [wordLength]
  | cons x xs ih =>
    simp only [wordLength,ih,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega

def materialiseCount {w : Nat} (large : 12<2^w) (ws : List (Word w)) (m : Nat) (eq : m=ws.length)
    (room : ws.length+2<2^w) : Action w (Buffer w) :=
  let r := allocate (emptyHeap w) (lit large 9 (by decide)) m (eq ▸ room)
    (by change 2<2^w; omega) (fun _ => ⟨zeroWord w,2*fee w⟩)
  let out := writeForward r.value r.heap 2 ws (by omega)
  ⟨⟨r.value,⟨m,by omega⟩⟩,out.heap,r.bitOperations+out.bitOperations+12*fee w⟩

theorem materialise_count_value {w : Nat} (large : 12<2^w) (ws : List (Word w)) (m : Nat)
    (eq : m=ws.length) (room : ws.length+2<2^w) :
    materialiseCount large ws m eq room=materialise large ws room := by
  subst m
  rw [materialiseCount.eq_def,materialise.eq_def]

theorem volume_poly (I : Instance) :
    volume I≤1089*(N I+1)^4*(ceilLog2 (I.params.K+1)+1) := by
  let A := N I+1
  let v := (Bridge.vertices I).length
  have cap : v≤32*A^2 := CanonicalArena.canonical_size I
  have one := Nat.one_le_pow 2 A (by dsimp only [A]; omega)
  have small : v+1≤33*A^2 := by omega
  have sq := Nat.pow_le_pow_left small 2
  rw [Nat.mul_pow,←Nat.pow_mul] at sq
  exact Nat.mul_le_mul_right _ sq

theorem words_buffer_room (I : Instance) (b : Nat) (fit : InputFits I b) :
    (wordsWork I b fit (construct I b fit) rfl).value.length+2<2^(globalWidth I b+1) := by
  let A := N I+1
  let k := ceilLog2 (I.params.K+1)+1
  let m := (wordsWork I b fit (construct I b fit) rfl).value.length
  have len : m≤1500*volume I := by
    dsimp only [m]
    rw [words_work_value]
    simpa only [volume,Nat.mul_assoc] using ten_query_words I b fit
  have pos : 0<A := by dsimp only [A]; omega
  have A6 : A^4≤A^6 := Nat.pow_le_pow_right pos (by decide)
  have scale := Nat.mul_le_mul_left 1500 (Nat.le_trans (volume_poly I)
    (Nat.mul_le_mul_right k (Nat.mul_le_mul_left 1089 A6)))
  have c : 1500*(1089*A^6*k)=1633500*(A^6*k) := by
    rw [←show (1500*1089:Nat)=1633500 by decide]
    ac_rfl
  rw [c] at scale
  have one : 1≤A^6*k := Nat.mul_le_mul (Nat.one_le_pow 6 A pos) (show 1≤k by omega)
  have big := words_capacity I b
  have bound : m+2<2^(globalWidth I b) := by
    change 7000000*A^6*k<2^(globalWidth I b) at big
    rw [Nat.mul_assoc] at big
    omega
  exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

structure Serialized (q : Nat) where
  witness : World q
  buffer : Action (q+1) (Buffer (q+1))
  bitOperations : Nat

def emit (I : Instance) (b : Nat) (fit : InputFits I b) : Serialized (globalWidth I b) :=
  let world := construct I b fit
  let words := wordsWork I b fit world rfl
  let n := wordLength words.value
  let buf := materialiseCount (widened_large (global_large I b)) words.value n.value (word_length_value _)
    (words_buffer_room I b fit)
  let layout := layoutWork I b
  ⟨world,buf,world.bitOperations+words.bitOperations+n.bitOperations+buf.bitOperations+
    64*fee layout.value+40*layout.bitOperations⟩

theorem fee_widen (q : Nat) : fee (q+1)≤2*fee q := by
  unfold fee
  have a : (q+4)^2≤2*(q+3)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  have h := Nat.mul_le_mul_left 2048 a
  simpa only [Nat.mul_left_comm 2048 2] using h

theorem emit_buffer (I : Instance) (b : Nat) (fit : InputFits I b) :
    let e := emit I b fit
    BufferRep e.buffer.heap e.buffer.value (certificateWords (actualImage I b fit)) ∧
    e.buffer.heap.next=2 ∧ e.buffer.heap.allocatedWords=(certificateWords (actualImage I b fit)).length+2 := by
  let ws := (wordsWork I b fit (construct I b fit) rfl).value
  have a := materialise_rep (widened_large (global_large I b)) ws (words_buffer_room I b fit)
  have eq := words_work_value I b fit
  dsimp only [emit]
  rw [materialise_count_value]
  refine ⟨?_,a.2.1,?_⟩
  · rw [←eq]
    exact a.1
  · rw [←eq]
    exact a.2.2.1

theorem serial_charge_add (a b c d layout F G D : Nat)
    (vol : 1≤D) (wide : G≤2*F) (words : a≤80000*D*F)
    (len : b≤(8*(1500*D)+4)*G) (buf : c≤(13*(1500*D)+21)*G) (layoutEq : d=64*F) :
    a+b+c+d+40*layout≤150000*D*F+40*layout := by
  have bf := Nat.mul_le_mul_left (8*(1500*D)+4) wide
  have cf := Nat.mul_le_mul_left (13*(1500*D)+21) wide
  have eq1 : (8*(1500*D)+4)*(2*F)=(24000*D+8)*F := by
    rw [←Nat.mul_assoc,Nat.add_mul]
    have h : 8*(1500*D)*2=24000*D := by rw [←show (8*1500*2:Nat)=24000 by decide]; ac_rfl
    rw [h]
  have eq2 : (13*(1500*D)+21)*(2*F)=(39000*D+42)*F := by
    rw [←Nat.mul_assoc,Nat.add_mul]
    have h : 13*(1500*D)*2=39000*D := by rw [←show (13*1500*2:Nat)=39000 by decide]; ac_rfl
    rw [h]
  rw [eq1] at bf
  rw [eq2] at cf
  have pos := Nat.mul_le_mul_right F vol
  have bl := Nat.le_trans len bf
  have cl := Nat.le_trans buf cf
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at words bl cl pos ⊢
  omega

theorem emit_charge (I : Instance) (b : Nat) (fit : InputFits I b) :
    (emit I b fit).bitOperations≤2031000000000000000*budgetFactor I b+
      150000*volume I*fee (globalWidth I b)+40*(layoutWork I b).bitOperations := by
  let q := globalWidth I b
  let world := construct I b fit
  let words := wordsWork I b fit world rfl
  let n := wordLength words.value
  let buf := materialiseCount (widened_large (global_large I b)) words.value n.value (word_length_value _)
    (words_buffer_room I b fit)
  let layout := layoutWork I b
  have cap : words.value.length≤1500*volume I := by
    have eq : words.value=certificateWords (actualImage I b fit) := words_work_value I b fit
    rw [eq]
    simpa only [volume,Nat.mul_assoc] using ten_query_words I b fit
  have len := word_length_charge words.value
  have a : n.bitOperations≤(8*(1500*volume I)+4)*fee (q+1) := by
    change n.bitOperations=(8*words.value.length+4)*fee (q+1) at len
    rw [len]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 8 cap) 4)
  have c : buf.bitOperations≤(13*(1500*volume I)+21)*fee (q+1) := by
    dsimp only [buf]
    rw [materialise_count_value]
    exact Nat.le_trans (materialise_rep _ _ (words_buffer_room I b fit)).2.2.2
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 13 cap) 21))
  have tail := serial_charge_add words.bitOperations n.bitOperations buf.bitOperations (64*fee layout.value)
    layout.bitOperations (fee q) (fee (q+1)) (volume I) (volume_pos I) (fee_widen q) (words_work_cost I b fit)
    a c (by rw [layout_work_value])
  have start : world.bitOperations≤2031000000000000000*budgetFactor I b := construct_cost I b fit
  change world.bitOperations+words.bitOperations+n.bitOperations+buf.bitOperations+
    64*fee layout.value+40*layout.bitOperations≤_
  change _≤2031000000000000000*budgetFactor I b+150000*volume I*fee q+40*layout.bitOperations
  have h := Nat.add_le_add start tail
  simpa only [Nat.add_assoc] using h

theorem serialization_total (I : Instance) (b : Nat) (fit : InputFits I b) :
    (emit I b fit).bitOperations≤2100000000000000000*budgetFactor I b := by
  let A := N I+1
  let k := ceilLog2 (I.params.K+1)
  let L := combinedWidth I b
  have pos : 0<A := by dsimp only [A]; omega
  have kp : 1≤k := PowerStore.quota_depth_positive I
  have rise : A^4≤A^6 := Nat.pow_le_pow_right pos (by decide)
  have v := Nat.le_trans (volume_poly I) (Nat.mul_le_mul (Nat.mul_le_mul_left 1089 rise) (show k+1≤2*k by omega))
  have simple : 1089*A^6*(2*k)=2178*(A^6*k) := by rw [←show (1089*2:Nat)=2178 by decide]; ac_rfl
  rw [simple] at v
  have f : fee (globalWidth I b)≤16000000*L^2 := global_fee_linear I b
  have m := Nat.mul_le_mul (Nat.mul_le_mul_left 150000 v) f
  have eq : 150000*(2178*(A^6*k))*(16000000*L^2)=5227200000000000*budgetFactor I b := by
    change _=5227200000000000*(A^6*k*L^2)
    rw [←show (150000*2178*16000000:Nat)=5227200000000000 by decide]
    ac_rfl
  rw [eq] at m
  have h := emit_charge I b fit
  have l := layout_factor_bound I b
  omega

theorem serialized_codec_root (I : Instance) (b : Nat) (fit : InputFits I b) :
    let e := emit I b fit
    let p := actualImage I b fit
    e.witness=construct I b fit ∧ BufferRep e.buffer.heap e.buffer.value (certificateWords p) ∧
    e.buffer.heap.next=2 ∧ e.buffer.heap.allocatedWords=(certificateWords p).length+2 ∧
    parse (widened_large (global_large I b)) (wordStream (certificateWords p))=some p ∧
    e.bitOperations≤2100000000000000000*budgetFactor I b := by
  have h := emit_buffer I b fit
  exact ⟨rfl,h.1,h.2.1,h.2.2,actual_roundtrip I b fit,serialization_total I b fit⟩

end Ohlc.WitnessCertificate
