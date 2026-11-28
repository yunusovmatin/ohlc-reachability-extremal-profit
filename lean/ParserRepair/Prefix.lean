import ParserRepair.Packed
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier

def boundaryAt {w : Nat} (x : External w) (cap : Nat) : Prop :=
  x.claim.segment.val=1 ∧ x.claim.length.val=x.words.size ∧ x.claim.length.val+2<cap

instance {w : Nat} (x : External w) (cap : Nat) : Decidable (boundaryAt x cap) := by
  unfold boundaryAt
  infer_instance

theorem boundary_at_exact {w : Nat} (x : External w) (cap : Nat) (eq : cap=2^w) :
    boundaryAt x cap ↔ BoundaryOK x := by
  subst cap
  rfl

/-- Width is an explicit runtime argument through this generic entry. The
    comparison bound is built once and shared by preflight and the parser. -/
def prefixAt {w : Nat} (large : 12<2^w) (x : External w) :
    BitWork (Option (CertificateImage w)) :=
  let F := fee (parserWidth w)
  let cap := doubleWork (parserWidth w) w 1 0
  let eq : cap.value=2^w := by rw [double_value,Nat.one_mul]
  let fixed := preflightFee x+cap.bitOperations+64*F
  if boundaryAt x cap.value then
    let body := packedAt x.words large cap.value eq
    ⟨body.value,fixed+body.bitOperations⟩
  else ⟨none,fixed⟩

theorem prefix_at_value {w : Nat} (large : 12<2^w) (x : External w) :
    (prefixAt large x).value=if BoundaryOK x then parsePacked large x.words.toList else none := by
  have e : (doubleWork (parserWidth w) w 1 0).value=2^w := by rw [double_value,Nat.one_mul]
  unfold prefixAt
  simp only [boundary_at_exact x _ e,packed_at_value]
  split <;> rfl

theorem prefix_at_bad {w : Nat} (large : 12<2^w) (x : External w) (bad : ¬BoundaryOK x) :
    prefixAt large x=⟨none,preflightFee x+(8*w+72)*fee (parserWidth w)⟩ := by
  have e : (doubleWork (parserWidth w) w 1 0).value=2^w := by rw [double_value,Nat.one_mul]
  unfold prefixAt
  simp only [boundary_at_exact x _ e,if_neg bad,double_cost,
    Nat.zero_add,BitWork.mk.injEq,true_and,Nat.add_mul]
  omega

theorem prefix_at_cost {w : Nat} (large : 12<2^w) (x : External w) :
    (prefixAt large x).bitOperations≤preflightFee x+(24300*x.words.size+8*w+54072)*fee (parserWidth w) := by
  unfold prefixAt
  dsimp only
  rw [double_cost,Nat.zero_add]
  split
  · dsimp only
    have cost := packed_at_cost x.words large (doubleWork (parserWidth w) w 1 0).value (by rw [double_value,Nat.one_mul])
    simp only [Nat.add_mul,Nat.mul_assoc] at cost ⊢
    omega
  · dsimp only
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega

/-- The verified width computation runs on every branch. Transport between
    equal widths is proof-only. -/
def parseConfigured (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    BitWork (Option (CertificateImage (globalWidth I b+1))) :=
  let cfg := configuration I b
  let q := cfg.value+1
  let same : q=globalWidth I b+1 := congrArg (·+1) (configuration_value I b)
  let inp : External q := cast (congrArg External same.symm) x
  let large : 12<2^q := same.symm ▸ widened_large (global_large I b)
  let out := prefixAt large inp
  ⟨cast (congrArg (fun k=>Option (CertificateImage k)) same) out.value,
    cfg.bitOperations+out.bitOperations+64*fee (parserWidth q)⟩

theorem prefix_transport (I : Instance) (b : Nat) (x : External (globalWidth I b+1))
    (q : Nat) (same : q=globalWidth I b+1) :
    let a := prefixAt (same.symm ▸ widened_large (global_large I b))
      (cast (congrArg External same.symm) x)
    (cast (congrArg (fun k=>Option (CertificateImage k)) same) a.value,
      a.bitOperations,fee (parserWidth q))=
    ((prefixAt (widened_large (global_large I b)) x).value,
      (prefixAt (widened_large (global_large I b)) x).bitOperations,fee (parserWidth (globalWidth I b+1))) := by
  subst q
  rfl

theorem prefix_eq (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    parseConfigured I b x=⟨(prefixAt (widened_large (global_large I b)) x).value,
      (configuration I b).bitOperations+(prefixAt (widened_large (global_large I b)) x).bitOperations+
        64*fee (parserWidth (globalWidth I b+1))⟩ := by
  have e := prefix_transport I b x ((configuration I b).value+1)
    (congrArg (·+1) (configuration_value I b))
  exact congrArg (fun (p : Option (CertificateImage (globalWidth I b+1)) × Nat × Nat) =>
    (⟨p.1,(configuration I b).bitOperations+p.2.1+64*p.2.2⟩ : BitWork _)) e

theorem prefix_value (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    (parseConfigured I b x).value=(guardedParse x).value := by
  rw [prefix_eq]
  dsimp only
  rw [prefix_at_value]
  by_cases ok : BoundaryOK x
  · simp only [if_pos ok,guardedParse,read_external_good _ ok,parse_work_value]
  · rw [if_neg ok,(guarded_parse_rejected_charge x ok).1]

theorem prefix_bad (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) (bad : ¬BoundaryOK x) :
    parseConfigured I b x=⟨none,(configuration I b).bitOperations+preflightFee x+
      (8*(globalWidth I b+1)+136)*fee (parserWidth (globalWidth I b+1))⟩ := by
  rw [prefix_eq,prefix_at_bad _ _ bad]
  simp only [BitWork.mk.injEq,true_and,Nat.add_mul]
  omega

theorem width_traversal_charged (I : Instance) (b : Nat) :
    2*I.rest.length≤(configuration I b).bitOperations := by
  unfold configuration
  dsimp only
  rw [Preparation.length_charge]
  have Fpos : 1≤fee (16*(b+digits I.params.K 0+digits ((Preparation.lengthWork I.rest).value+1) 0+4)+1) := by
    unfold fee
    have := Nat.one_le_pow 2
      (16*(b+digits I.params.K 0+digits ((Preparation.lengthWork I.rest).value+1) 0+4)+1+3) (by omega)
    omega
  have h := Nat.mul_le_mul_left (2*I.rest.length) Fpos
  simp only [Nat.mul_one] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by omega))

theorem prefix_polynomial (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    (parseConfigured I b x).bitOperations≤50000000000*(scale I b x)^3 := by
  let s := scale I b x
  let w := globalWidth I b+1
  have config := configuration_polynomial I b x.words.size
  change _≤30408704*s^3 at config
  have f := scale_fee I b x
  change _≤524288*s^2 at f
  have c := prefix_at_cost (widened_large (global_large I b)) x
  change _≤preflightFee x+(24300*x.words.size+8*w+54072)*fee (parserWidth w) at c
  have coeff : 24300*x.words.size+8*w+54136≤54136*s := by unfold s scale w; omega
  have f' := Nat.mul_le_mul coeff f
  rw [Nat.mul_mul_mul_comm,show s*s^2=s^3 by rw [Nat.pow_succ s 2,Nat.mul_comm]] at f'
  have pre : preflightFee x≤4194304*s^2 := by
    have q := preflight_width_le x
    change w+natWidth x.words.size+4+3≤8*(w+x.words.size+1) at q
    have ws : w+x.words.size+1≤s := by unfold s scale w; omega
    have h := Nat.mul_le_mul_left (32*2048) (Nat.pow_le_pow_left
      (Nat.le_trans q (Nat.mul_le_mul_left 8 ws)) 2)
    simpa only [preflightFee,fee,Nat.mul_pow,←Nat.mul_assoc] using h
  have lift := raise_pow (scale_positive I b x) (show 2≤3 by decide)
  change s^2≤s^3 at lift
  rw [prefix_eq]
  dsimp only
  change _+_+64*fee (parserWidth w)≤50000000000*s^3
  dsimp only [w] at c f' ⊢
  simp only [Nat.add_mul,Nat.mul_assoc] at c f'
  omega

theorem prefix_frames (I : Instance) (b : Nat) (x : External (globalWidth I b+1))
    (img : CertificateImage (globalWidth I b+1)) (ok : (parseConfigured I b x).value=some img) :
    BoundaryOK x ∧ parsePacked (widened_large (global_large I b)) x.words.toList=some img ∧
    Frame (widened_large (global_large I b)) x.words.toList 16 (List.finRange 10) img.queries :=
  guarded_parse_good x img ((prefix_value I b x).symm.trans ok)

end Ohlc.ParserRepair



