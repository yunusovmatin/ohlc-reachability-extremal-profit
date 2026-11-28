import PostShape.Result
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Ohlc.PostShape
open Weighted Storage Bit Arena Tropical CompleteVerifier GuardedVerifier
open Continuation RecordStore WitnessCertificate StoredNodes ChargedGraph SingleQuery
attribute [local irreducible] readObserved evaluateObserved scoreWork headerObserved

theorem directory_query_cost {w : Nat} (H : Heap (parserWidth w)) (d : Bank (parserWidth w) 166)
    (cap : Nat) (ce : cap=2^w) (i : Fin 10) :
    (Continuation.readQuery H d cap ce i).bitOperations≤417*fee (parserWidth w) := by
  have h := read_headers_cost d cap ce 1 i.val (by have hi:=i.isLt;omega)
  have offsets : (queryOffsets H i).bitOperations=14*fee (parserWidth w) := by
    unfold queryOffsets readSlice readWord
    dsimp only
    omega
  unfold Continuation.readQuery
  dsimp only
  split <;> dsimp only <;> omega

theorem evaluate_selected_cost_exact (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (cap : Nat) (ce : cap=2^(globalWidth I b+1)) (F w : Nat) (same : w=globalWidth I b)
    (trust : BoundaryOK x) (base : Nat) (a : QueryImage (globalWidth I b+1))
    (here : ParsedHere (widened_large (global_large I b)) i x base a)
    (read : (Continuation.readQuery H d cap ce i).value=some ⟨a.hdr,base,advance base a.hdr⟩) :
    (evaluateObserved I b fit i x H d cap ce F w same).bitOperations=
      (Continuation.readQuery H d cap ce i).bitOperations+64*F+
        (queryOne I b fit i x trust base a here).bitOperations := by
  have physical : advance base a.hdr≤x.words.size := physically_backed here
  have room := pool_space x trust base (headerCount a.hdr) physical
  have guard : advance base a.hdr=advance base a.hdr ∧ advance base a.hdr≤x.words.size ∧
      22*headerCount a.hdr+2<cap := ⟨rfl,physical,ce.symm ▸ room⟩
  unfold evaluateObserved
  dsimp only
  simp only [read_query_cached_exact,read]
  have ok : True ∧ advance base a.hdr≤x.words.size ∧ 22*headerCount a.hdr+2<cap :=
    ⟨trivial,guard.2⟩
  rw [dif_pos ok]
  exact congrArg (fun h : BitWork (Option Weight) =>
    (Continuation.readQuery H d cap ce i).bitOperations+64*F+h.bitOperations)
    ((header_observed_exact I b fit i x base a.hdr physical room w same).trans
      (header_query_exact I b fit i x trust base a here physical room))

theorem read_observed_polynomial (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (trust : BoundaryOK x) (base : Nat) (a : QueryImage (globalWidth I b+1))
    (here : ParsedHere (widened_large (global_large I b)) i x base a)
    (read : (Continuation.readQuery H d (2^(globalWidth I b+1)) rfl i).value=
      some ⟨a.hdr,base,advance base a.hdr⟩) :
    (readObserved I b fit i x H d).bitOperations≤1500000000000000000*(scale I b x)^9 := by
  unfold readObserved
  dsimp only
  let cfg := configuration I b
  let w := cfg.value+1
  let F := fee (parserWidth w)
  let cap := doubleWork (parserWidth w) w 1 0
  have ce : cap.value=2^(globalWidth I b+1) := by
    unfold cap
    rw [double_value,Nat.one_mul]
    unfold w cfg
    rw [configuration_value]
  have r (n : Nat) (eq : n=2^(globalWidth I b+1)) :
      (Continuation.readQuery H d n eq i).value=some ⟨a.hdr,base,advance base a.hdr⟩ := by
    subst n
    exact read
  change cfg.bitOperations+cap.bitOperations+
    (evaluateObserved I b fit i x H d cap.value ce F cfg.value (configuration_value I b)).bitOperations+
      16*F≤_
  rw [evaluate_selected_cost_exact I b fit i x H d _ ce _ _ _ trust base a here (r _ ce)]
  let s := scale I b x
  have wbound : w≤s := by
    unfold w cfg s scale
    rw [configuration_value]
    omega
  have ws : w+1≤s := by
    unfold w cfg s scale
    rw [configuration_value]
    omega
  have f : F≤524288*s^2 := StoredKeys.fee_bound _ _ ws
  have c := configuration_polynomial I b x.words.size
  have qb := query_one_cost I b fit i x trust base a here
  have dir := directory_query_cost H d cap.value ce i
  have feeEq : fee (parserWidth (globalWidth I b+1))=F :=
    congrArg (fun z=>fee (parserWidth (z+1))) (configuration_value I b).symm
  rw [feeEq] at dir
  have capEq : cap.bitOperations=(8*w+8)*F := by
    unfold cap
    rw [double_cost,Nat.zero_add]
  have m : cap.bitOperations≤(16*s)*(524288*s^2) := by
    rw [capEq]
    exact Nat.mul_le_mul (by omega) f
  have norm : (16*s)*(524288*s^2)=8388608*s^3 := by
    calc
      _ = (16*524288)*(s*s^2) := by ac_rfl
      _ = _ := by rw [←Nat.pow_succ']
  rw [norm] at m
  have d2 := scale_monomial 524288 2 (by decide) s (scale_positive I b x)
  have d3 := scale_monomial 8388608 3 (by decide) s (scale_positive I b x)
  have d4 := scale_monomial 30408704 3 (by decide) s (scale_positive I b x)
  change cfg.bitOperations≤30408704*s^3 at c
  change _≤10^18*s^9 at qb
  change _≤1500000000000000000*s^9
  omega

end Ohlc.PostShape
