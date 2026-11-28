import RecordStore.Registers
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

def outputChecks (q cap w : Nat) (f : Fin 16 → BitWork Nat) : BitWork Bool :=
  both q (isEq q (f 0) (literal q 1)) (both q (isEq q (f 1) (literal q w)) (both q (isEq q (f 2) (literal q 10)) (both q (isLe q (f 3) (literal q 10)) (both q (isLe q (f 4) (literal q 10)) (both q (isLe q (f 5) (literal q 10)) (both q (isLe q (f 6) (literal q 10)) (both q (isLe q (f 15) (literal q 1)) (both q (weightTest q cap (f 7) (f 8)) (both q (weightTest q cap (f 9) (f 10)) (both q (weightTest q cap (f 11) (f 12)) (weightTest q cap (f 13) (f 14))))))))))))

def headerChecks (q cap : Nat) (id : Fin 10) (f : Fin 15 → BitWork Nat) : BitWork Bool :=
  both q (isEq q (f 0) (literal q id.val)) (both q (isEq q (f 1) (literal q (componentNumber (TenStore.componentAt id)))) (both q (isEq q (f 2) (literal q (if TenStore.signAt id then 1 else 0))) (both q (isEq q (f 3) (literal q 1)) (either q (both q (isEq q (f 7) (literal q 0)) (both q (isEq q (f 8) (literal q 0)) (both q (isEq q (f 9) (literal q 0)) (both q (isEq q (f 10) (literal q 0)) (both q (isEq q (f 11) (literal q 0)) (both q (isEq q (f 12) (literal q 0)) (both q (isEq q (f 13) (literal q 0)) (isEq q (f 14) (literal q 0)))))))))
    (both q (isEq q (f 7) (literal q 1)) (both q (refTest q (f 4) (f 5) (f 8) (f 9) (f 10) (f 11)) (finTest q cap (f 13) (f 14))))))))

def outputPacket {w : Nat} (f : Fin 16 → Word w) : OutputPacket w :=
  ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,⟨⟨f 7,f 8⟩,⟨f 9,f 10⟩,⟨f 11,f 12⟩,⟨f 13,f 14⟩,f 15⟩⟩

def headerPacket {w : Nat} (f : Fin 15 → Word w) : QueryHeader w :=
  ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,⟨f 7,⟨f 8,f 9,f 10,f 11⟩,f 12,⟨f 13,f 14⟩⟩⟩

theorem output_packet_exact {w : Nat} (f : Fin 16 → Word w) :
    outputOfFields (List.ofFn f)=some (outputPacket f) := rfl

theorem header_packet_exact {w : Nat} (f : Fin 15 → Word w) :
    headerOfFields (List.ofFn f)=some (headerPacket f) := rfl

theorem output_checks_exact {w : Nat} (large : 12<2^w) (cap : Nat) (ce : cap=2^w)
    (q : Nat) (f : Fin 16 → BitWork Nat) (g : Fin 16 → Word w) (same : ∀ i,(f i).value=(g i).val) :
    (outputChecks q cap w f).value=outputGate large cap ce (outputPacket g) := by
  simp only [outputChecks,outputGate,outputPacket,weight_test_value,both,isEq,isLe,cmp,literal,same,
    Bool.decide_and,Bool.and_assoc]
  rw [weight_pair_exact large cap ce (⟨g 7,g 8⟩ : Wire w)]
  rw [weight_pair_exact large cap ce (⟨g 9,g 10⟩ : Wire w)]
  rw [weight_pair_exact large cap ce (⟨g 11,g 12⟩ : Wire w)]
  rw [weight_pair_exact large cap ce (⟨g 13,g 14⟩ : Wire w)]

theorem root_scalar_exact {w : Nat} (large : 12<2^w) (cap : Nat) (ce : cap=2^w)
    (n d : Nat) (p : RootPacket w) :
    (decide (p.present.val=0 ∧ p.key.kind.val=0 ∧ p.key.stage.val=0 ∧ p.key.start.val=0 ∧
      p.key.finish.val=0 ∧ p.count.val=0 ∧ p.gain.tag.val=0 ∧ p.gain.payload.val=0) ||
      (decide (p.present.val=1) && refFieldsOK n d p.key.kind.val p.key.stage.val p.key.start.val p.key.finish.val &&
        finitePair cap p.gain.tag.val p.gain.payload.val)) =
    (rootBound large cap ce n d p).isSome := by
  have blank : (p.present.val=0 ∧ p.key.kind.val=0 ∧ p.key.stage.val=0 ∧ p.key.start.val=0 ∧
      p.key.finish.val=0 ∧ p.count.val=0 ∧ p.gain.tag.val=0 ∧ p.gain.payload.val=0) ↔ p=blankRoot w := by
    rcases p with ⟨a,⟨b,c,d,e⟩,f,⟨g,h⟩⟩
    simp only [blankRoot,blankRef,infinityWire,zeroWord,RootPacket.mk.injEq,RefPacket.mk.injEq,Wire.mk.injEq,
      Fin.ext_iff,and_assoc]
  unfold rootBound
  rw [finite_pair_exact large cap ce,ref_fields_exact]
  by_cases z : p.present.val=0
  · by_cases b : p=blankRoot w
    · subst p; rfl
    · have no : ¬p.present.val=1 := by omega
      have bad := fun h => b (blank.mp h)
      rw [show decide _ = false from decide_eq_false_iff_not.mpr bad]
      simp [b,no,z]
  · have notBlank : ¬p=blankRoot w := fun h=>z (blank.mpr h).1
    by_cases o : p.present.val=1
    · simp only [blank,notBlank,o,z,decide_true,decide_false,Bool.false_or,Bool.true_and,if_false,if_true]
      cases decodeRef n d p.key <;> cases gainBound large cap ce p.gain <;> rfl
    · simp [blank,notBlank,o,z]

theorem header_checks_exact {w : Nat} (large : 12<2^w) (cap : Nat) (ce : cap=2^w)
    (q : Nat) (id : Fin 10) (f : Fin 15 → BitWork Nat) (g : Fin 15 → Word w) (same : ∀ i,(f i).value=(g i).val) :
    (headerChecks q cap id f).value=headerGate large cap ce id (headerPacket g) := by
  have h := root_scalar_exact large cap ce (g 4).val (g 5).val (headerPacket g).terminal
  simp only [headerPacket,Bool.decide_and,Bool.and_assoc] at h
  simp only [headerChecks,headerGate,headerPacket,ref_test_value,fin_test_value,
    both,either,isEq,cmp,literal,same,Bool.decide_and,Bool.and_assoc]
  rw [h]

theorem output_checks_cost {q k : Nat} (r : Bank q k) (cap w : Nat) (sel : Fin 16 → Fin k) :
    (outputChecks q cap w (fun i=>field r (sel i))).bitOperations=293*fee q := by
  simp only [outputChecks,weightTest,finTest,both,either,isEq,isLt,isLe,cmp,stepNat,literal,field,raw,readWord]
  omega

theorem header_checks_cost {q k : Nat} (r : Bank q k) (cap : Nat) (id : Fin 10) (sel : Fin 15 → Fin k) :
    (headerChecks q cap id (fun i=>field r (sel i))).bitOperations=234*fee q := by
  simp only [headerChecks,refTest,finTest,both,either,isEq,isLt,cmp,stepNat,literal,field,raw,readWord]
  omega

end Ohlc.RecordStore




