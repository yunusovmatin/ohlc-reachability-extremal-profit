import Gate5.Semantics
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace Ohlc.Gate5
open Storage Bit Arena Tropical Weighted RecordStore PostShape CompleteVerifier WitnessCertificate Witness GuardedVerifier ParserRepair StoredNodes Continuation SingleQuery
attribute [local irreducible] dispatchQueries prefixManifest checkedView guardedParse readReport

theorem score_fee {w : Nat} : fee (w+2)≤fee (parserWidth w) := by
  unfold fee
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  unfold parserWidth
  omega

theorem manifest_polynomial (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    (prefixManifest I b x).bitOperations≤60000000000*(scale I b x)^3 := by
  let w := globalWidth I b+1
  let S := scale I b x
  let F := fee (parserWidth w)
  have h := prefix_manifest_cost I b x
  have f : F≤524288*S^2 := scale_fee I b x
  have fm : fee w≤F := (parser_fee_mono w)
  have base : N I+w+x.words.size+2=S := by unfold S scale w;omega
  dsimp only at h
  rw [base] at h
  change (prefixManifest I b x).bitOperations≤51000000000*S^3+
    (2*(N I+1)+8*w+48)*fee w+(16*w+4716)*F at h
  have p := scale_positive I b x
  change 1≤S at p
  have n : N I+1≤S := by unfold S scale;omega
  have ws : w≤S := by unfold S scale w;omega
  have main : (2*(N I+1)+8*w+48)*fee w≤30408704*S^3 := by
    have l : 2*(N I+1)+8*w+48≤58*S := by omega
    have r := Nat.mul_le_mul l (Nat.le_trans fm f)
    rw [Nat.mul_mul_mul_comm,show S*S^2=S^3 by exact Nat.pow_succ'.symm] at r
    exact r
  have tail : (16*w+4716)*F≤2480930816*S^3 := by
    have l : 16*w+4716≤4732*S := by omega
    have r := Nat.mul_le_mul l f
    rw [Nat.mul_mul_mul_comm,show S*S^2=S^3 by exact Nat.pow_succ'.symm] at r
    exact r
  change _≤60000000000*S^3
  omega

theorem after_manifest_cost (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (v : View (globalWidth I b+1))
    (ok : (checkedView I b x).value=some v)
    (img : CertificateImage (globalWidth I b+1)) (len : img.queries.length=10)
    (w : Nat) (same : w=globalWidth I b+1)
    (H : Heap (parserWidth (globalWidth I b+1))) (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (man : (prefixManifest I b x).value=some (d,H))
    (parsed : (guardedParse x).value=some img) :
    (afterManifest I b fit w same x H d).bitOperations≤21000000000000000000*(scale I b x)^9 := by
  subst w
  let w := globalWidth I b+1
  let S := scale I b x
  let F := fee (parserWidth w)
  let G := fee (w+2)
  let B := 2000000000000000000*S^9
  let large := widened_large (global_large I b)
  let qs := dispatchQueries I b fit w rfl x H d
  have ds := stored_dispatch I b fit x v ok img len w rfl H d man parsed
  have v10 : qs.value.visits≤10 := ds.2.1
  have db : qs.bitOperations≤qs.value.visits*(B+58*G)+81*G := ds.2.2.2.2.2.2.2
  have cf := Nat.mul_le_mul_right (B+58*G) v10
  have gf : G≤F := score_fee
  have f : F≤524288*S^2 := scale_fee I b x
  have pos : 1≤S := scale_positive I b x
  have pw2 : S^2≤S^9 := raise_pow pos (by decide)
  have pw3 : S^3≤S^9 := raise_pow pos (by decide)
  have wr : w≤S := by unfold S scale w;omega
  have extra := read_report_cost large d qs.value.scores
  change _≤492*G+(8*w+2528)*F at extra
  have rt : (8*w+2528)*F≤1329594368*S^3 := by
    have l : 8*w+2528≤2536*S := by omega
    have r := Nat.mul_le_mul l f
    rw [Nat.mul_mul_mul_comm,show S*S^2=S^3 by exact Nat.pow_succ'.symm] at r
    exact r
  unfold afterManifest finishQueries
  dsimp only
  change (if qs.value.accepted then _ else _ : BitWork Bool).bitOperations≤21000000000000000000*S^9
  have cf' : qs.value.visits*(B+58*G) ≤ 20000000000000000000*S^9+580*G := by
    refine Nat.le_trans cf ?_
    simp only [B,Nat.mul_add,←Nat.mul_assoc]
    omega
  split
  · change qs.bitOperations+(readReport large d qs.value.scores).bitOperations+64*F≤_
    omega
  · change qs.bitOperations+64*F≤_
    omega

theorem guarded_cost (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) :
    (run I b fit x).bitOperations≤22000000000000000000*(N I+(globalWidth I b+1)+x.words.size+2)^9 := by
  let w := globalWidth I b+1
  let S := scale I b x
  let F := fee (parserWidth w)
  let cfg := configuration I b
  have ws : cfg.value+1=w := congrArg (·+1) (configuration_value I b)
  have eq : N I+(globalWidth I b+1)+x.words.size+2=S := by unfold S scale;omega
  have base : (prefixManifest I b x).bitOperations≤60000000000*S^3 := manifest_polynomial I b x
  have build : cfg.bitOperations≤30408704*S^3 := configuration_polynomial I b x.words.size
  have f : F≤524288*S^2 := scale_fee I b x
  have pos : 1≤S := scale_positive I b x
  have p2 : S^2≤S^9 := raise_pow pos (by decide)
  have p3 : S^3≤S^9 := raise_pow pos (by decide)
  rw [eq]
  unfold run
  dsimp only
  cases check : (checkedView I b x).value with
  | none =>
    have p := (prefix_manifest_exact I b x).2 check
    simp only [p]
    change (prefixManifest I b x).bitOperations+cfg.bitOperations+64*fee (parserWidth (cfg.value+1))≤_
    rw [ws]
    change _+64*F≤_
    omega
  | some v =>
    obtain ⟨d,H,img,man,parsed,_,_,len,_,_,_,_⟩ := parsed_handoff I b x v check
    have one := after_manifest_cost I b fit x v check img len (cfg.value+1) ws H d man parsed
    change (afterManifest I b fit (cfg.value+1) ws x H d).bitOperations≤21000000000000000000*S^9 at one
    simp only [man]
    change (prefixManifest I b x).bitOperations+cfg.bitOperations+64*fee (parserWidth (cfg.value+1))+
      (afterManifest I b fit (cfg.value+1) ws x H d).bitOperations≤_
    have feeEq : fee (parserWidth (cfg.value+1))=F := congrArg (fun q=>fee (parserWidth q)) ws
    rw [feeEq]
    change _≤22000000000000000000*S^9
    omega

end Ohlc.Gate5




