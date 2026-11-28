import RecordStore.CodeShape
import RecordStore.Directory
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

instance {w : Nat} (cap : Nat) (p : CodePacket w) : Decidable (codeShape cap p) := by
  unfold codeShape LiveWire WaitingWire ZeroWire FiniteWire
  infer_instance

def codeChecks (q cap : Nat) (f : Fin 8 → BitWork Nat) : BitWork Bool :=
  let waiting := both q (isEq q (f 2) (literal q 0)) (both q (isEq q (f 3) (literal q 1)) (isEq q (f 4) (literal q 0)))
  let live := either q waiting (both q (isEq q (f 2) (literal q 1)) (finTest q cap (f 3) (f 4)))
  let val := finTest q cap (f 5) (f 6)
  let noValue := both q (isEq q (f 5) (literal q 1)) (isEq q (f 6) (literal q 0))
  either q (both q (isEq q (f 0) (literal q 0)) (both q (live) (both q (noValue) (isEq q (f 7) (literal q 0))))) (either q (both q (either q (isEq q (f 0) (literal q 1)) (isEq q (f 0) (literal q 2))) (both q (live) (both q (val) (isEq q (f 7) (literal q 0))))) (either q (both q (either q (isEq q (f 0) (literal q 3)) (either q (isEq q (f 0) (literal q 4)) (isEq q (f 0) (literal q 6)))) (both q (waiting) (both q (val) (isLe q (f 7) (literal q 1))))) (either q (both q (isEq q (f 0) (literal q 5)) (both q (waiting) (both q (noValue) (isEq q (f 7) (literal q 0))))) (either q (both q (isEq q (f 0) (literal q 7)) (both q (isEq q (f 1) (literal q 0)) (both q (live) (both q (noValue) (isEq q (f 7) (literal q 0)))))) (both q (isEq q (f 0) (literal q 8)) (both q (isLe q (f 1) (literal q 2)) (both q (waiting) (both q (noValue) (isEq q (f 7) (literal q 0))))))))))

theorem code_checks_shape {w : Nat} (q cap : Nat) (f : Fin 8 → BitWork Nat)
    (p : CodePacket w) (same : ∀ i, (f i).value=(codeField p i).val) :
    (codeChecks q cap f).value=decide (codeShape cap p) := by
  simp only [codeChecks,codeShape,LiveWire,WaitingWire,ZeroWire,FiniteWire,fin_test_value,
    either,both,isEq,isLe,cmp,literal,same,codeField,Bool.decide_and,Bool.decide_or,
    decide_eq_true_eq,Bool.and_assoc,Bool.or_assoc]
  simp

theorem code_checks_exact {w : Nat} (large : 12<2^w) (cap : Nat) (ce : cap=2^w)
    (q : Nat) (f : Fin 8 → BitWork Nat) (p : CodePacket w)
    (same : ∀ i,(f i).value=(codeField p i).val) :
    (codeChecks q cap f).value=(codeBound large cap ce p).isSome := by
  rw [code_checks_shape q cap f p same]
  have h := code_shape_exact large cap ce p
  cases e : (codeBound large cap ce p).isSome
  · simp only [e,Bool.false_eq_true] at h
    exact decide_eq_false_iff_not.mpr h.mp
  · simp only [e,true_iff] at h
    exact decide_eq_true (h.mpr trivial)

def slotPacket {w : Nat} (g : Fin 22 → Word w) : SlotPacket w :=
  ⟨g 0,g 1,g 2,g 3,⟨g 4,g 5⟩,⟨g 6,g 7,g 8,g 9⟩,⟨g 10,g 11,g 12,g 13⟩,
    ⟨g 14,g 15,g 16,⟨g 17,g 18⟩,⟨g 19,g 20⟩,g 21⟩⟩

theorem slot_packet_exact {w : Nat} (g : Fin 22 → Word w) :
    slotOfFields (List.ofFn g)=some (slotPacket g) := rfl

def slotChecks (q cap n d : Nat) (f : Fin 22 → BitWork Nat) : BitWork Bool :=
  let blank := both q (isEq q (f 0) (literal q 0)) (both q (isEq q (f 1) (literal q 0)) (both q (isEq q (f 2) (literal q 0)) (both q (isEq q (f 3) (literal q 0)) (both q (isEq q (f 4) (literal q 0)) (both q (isEq q (f 5) (literal q 0)) (both q (isEq q (f 6) (literal q 0)) (both q (isEq q (f 7) (literal q 0)) (both q (isEq q (f 8) (literal q 0)) (both q (isEq q (f 9) (literal q 0)) (both q (isEq q (f 10) (literal q 0)) (both q (isEq q (f 11) (literal q 0)) (both q (isEq q (f 12) (literal q 0)) (both q (isEq q (f 13) (literal q 0)) (both q (isEq q (f 14) (literal q 0)) (both q (isEq q (f 15) (literal q 0)) (both q (isEq q (f 16) (literal q 0)) (both q (isEq q (f 17) (literal q 0)) (both q (isEq q (f 18) (literal q 0)) (both q (isEq q (f 19) (literal q 0)) (both q (isEq q (f 20) (literal q 0)) (isEq q (f 21) (literal q 0))))))))))))))))))))))
  let leftBlank := both q (isEq q (f 6) (literal q 0)) (both q (isEq q (f 7) (literal q 0)) (both q (isEq q (f 8) (literal q 0)) (isEq q (f 9) (literal q 0))))
  let rightBlank := both q (isEq q (f 10) (literal q 0)) (both q (isEq q (f 11) (literal q 0)) (both q (isEq q (f 12) (literal q 0)) (isEq q (f 13) (literal q 0))))
  let codeBlank := both q (isEq q (f 14) (literal q 0)) (both q (isEq q (f 15) (literal q 0)) (both q (isEq q (f 16) (literal q 0)) (both q (isEq q (f 17) (literal q 0)) (both q (isEq q (f 18) (literal q 0)) (both q (isEq q (f 19) (literal q 0)) (both q (isEq q (f 20) (literal q 0)) (isEq q (f 21) (literal q 0))))))))
  let endpoints := both q (isLt q (f 1) (literal q n)) (isLt q (f 2) (literal q n))
  let gain := finTest q cap (f 4) (f 5)
  let empty := both q (isEq q (f 0) (literal q 1)) (both q (leftBlank) (both q (rightBlank) (codeBlank)))
  let edge := both q (isEq q (f 0) (literal q 2)) (both q (leftBlank) (both q (rightBlank) (codeChecks q cap (fun i => f ⟨14+i.val,by have h:=i.isLt;omega⟩))))
  let join := both q (isEq q (f 0) (literal q 3)) (both q (codeBlank) (both q (refTest q (literal q n) (literal q d) (f 6) (f 7) (f 8) (f 9)) (refTest q (literal q n) (literal q d) (f 10) (f 11) (f 12) (f 13))))
  either q blank (both q endpoints (both q gain (either q empty (either q edge join))))

theorem blank_ref_scalar {w : Nat} (p : RefPacket w) :
    (p.kind.val=0 ∧ p.stage.val=0 ∧ p.start.val=0 ∧ p.finish.val=0) ↔ p=blankRef w := by
  cases p
  simp only [blankRef,zeroWord,RefPacket.mk.injEq,Fin.ext_iff,and_assoc]

theorem blank_code_scalar {w : Nat} (p : CodePacket w) :
    (p.tag.val=0 ∧ p.index.val=0 ∧ p.active.val=0 ∧ p.peak.tag.val=0 ∧ p.peak.payload.val=0 ∧
      p.finalPeak.tag.val=0 ∧ p.finalPeak.payload.val=0 ∧ p.flag.val=0) ↔ p=blankCode w := by
  rcases p with ⟨a,b,c,⟨d,e⟩,⟨f,g⟩,h⟩
  simp only [blankCode,infinityWire,zeroWord,CodePacket.mk.injEq,Wire.mk.injEq,Fin.ext_iff,and_assoc]

theorem blank_slot_scalar {w : Nat} (p : SlotPacket w) :
    (p.tag.val=0 ∧ p.start.val=0 ∧ p.finish.val=0 ∧ p.count.val=0 ∧
      p.gain.tag.val=0 ∧ p.gain.payload.val=0 ∧ p.left=blankRef w ∧
      p.right=blankRef w ∧ p.code=blankCode w) ↔ p=blankSlot w := by
  rcases p with ⟨a,b,c,d,⟨e,f⟩,g,h,i⟩
  simp only [blankSlot,infinityWire,zeroWord,SlotPacket.mk.injEq,Wire.mk.injEq,Fin.ext_iff,and_assoc]

def slotShape {w : Nat} (cap n d : Nat) (p : SlotPacket w) : Prop :=
  p=blankSlot w ∨ (p.start.val<n ∧ p.finish.val<n ∧ FiniteWire cap p.gain ∧
    ((p.tag.val=1 ∧ p.left=blankRef w ∧ p.right=blankRef w ∧ p.code=blankCode w) ∨
     (p.tag.val=2 ∧ p.left=blankRef w ∧ p.right=blankRef w ∧ codeShape cap p.code) ∨
     (p.tag.val=3 ∧ p.code=blankCode w ∧
       refFieldsOK n d p.left.kind.val p.left.stage.val p.left.start.val p.left.finish.val=true ∧
       refFieldsOK n d p.right.kind.val p.right.stage.val p.right.start.val p.right.finish.val=true)))

instance {w : Nat} (cap n d : Nat) (p : SlotPacket w) : Decidable (slotShape cap n d p) := by
  unfold slotShape FiniteWire
  infer_instance

theorem slot_shape_exact {w : Nat} (large : 12<2^w) (cap : Nat) (ce : cap=2^w)
    (n d : Nat) (p : SlotPacket w) :
    slotShape cap n d p ↔ (decodeBound large cap ce n d p).isSome=true := by
  have blank : p=blankSlot w → p.tag.val=0 := fun h=>h ▸ rfl
  unfold slotShape
  simp only [FiniteWire,finite_pair_exact large cap ce,code_shape_exact large cap ce,ref_fields_exact]
  by_cases z : p.tag.val=0
  · have a : p.tag.val≠1 := by omega
    have b : p.tag.val≠2 := by omega
    have c : p.tag.val≠3 := by omega
    by_cases e : p=blankSlot w
    · subst p; simp [decodeBound,blankSlot,zeroWord]
    · simp [decodeBound,z,e,a,b,c]
  · have nb : p≠blankSlot w := fun e=>z (blank e)
    simp only [nb,false_or,decodeBound,if_neg z]
    unfold WitnessIntegration.checkedIndex
    by_cases i : p.start.val<n <;> by_cases j : p.finish.val<n
    · simp only [i,j,dif_pos,true_and,Option.bind_some]
      cases g : gainBound large cap ce p.gain with
      | none => simp
      | some gain =>
        simp only [Option.bind_some,Option.isSome_some,true_and]
        unfold instrBound
        by_cases tag1 : p.tag.val=1
        · have t2 : p.tag.val≠2 := by omega
          have t3 : p.tag.val≠3 := by omega
          by_cases h : p.left=blankRef w ∧ p.right=blankRef w ∧ p.code=blankCode w <;>
            simp [tag1,t2,t3,h]
        · by_cases tag2 : p.tag.val=2
          · have t3 : p.tag.val≠3 := by omega
            by_cases h : p.left=blankRef w ∧ p.right=blankRef w
            · cases c : codeBound large cap ce p.code <;> simp [tag1,tag2,t3,h.1,h.2,c]
            · simp [tag1,tag2,t3,h,and_assoc]; intro a b; exact False.elim (h ⟨a,b⟩)
          · by_cases tag3 : p.tag.val=3
            · by_cases h : p.code=blankCode w
              · cases l : decodeRef n d p.left <;> cases r : decodeRef n d p.right <;>
                  simp [tag1,tag2,tag3,h,l,r]
              · simp [tag1,tag2,tag3,h]
            · simp [tag1,tag2,tag3]
    · simp [i,j]
    · simp [i,j]
    · simp [i,j]

theorem slot_checks_exact {w : Nat} (large : 12<2^w) (cap : Nat) (ce : cap=2^w)
    (q n d : Nat) (f : Fin 22 → BitWork Nat) (g : Fin 22 → Word w)
    (same : ∀ i,(f i).value=(g i).val) :
    (slotChecks q cap n d f).value=(decodeBound large cap ce n d (slotPacket g)).isSome := by
  let p := slotPacket g
  have code : (codeChecks q cap (fun i => f ⟨14+i.val,by have h:=i.isLt;omega⟩)).value=decide (codeShape cap p.code) := by
    apply code_checks_shape q cap _ p.code
    intro i
    rw [same]
    refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_
      (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun z=>Fin.elim0 z) i) i) i) i) i) i) i) i <;> first | rfl | exact Fin.elim0 i
  have l := blank_ref_scalar p.left
  have r := blank_ref_scalar p.right
  have c := blank_code_scalar p.code
  have b := blank_slot_scalar p
  have sh := slot_shape_exact large cap ce n d p
  unfold slotChecks
  simp only [code,ref_test_value,fin_test_value,both,either,isEq,isLt,cmp,literal,same]
  have a : (decide (slotShape cap n d p))=(decodeBound large cap ce n d p).isSome := by
    cases h : (decodeBound large cap ce n d p).isSome
    · exact decide_eq_false_iff_not.mpr (fun e=>by have := sh.mp e; rw [h] at this; cases this)
    · exact decide_eq_true (sh.mpr h)
  rw [←a]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  change _ ↔ slotShape cap n d p
  unfold slotShape
  rw [←b,←l,←r,←c]
  simp only [p,slotPacket,FiniteWire,and_assoc]

theorem slot_checks_cost {q k : Nat} (r : Bank q k) (cap n d : Nat) (sel : Fin 22 → Fin k) :
    (slotChecks q cap n d (fun i=>field r (sel i))).bitOperations≤2000*fee q := by
  simp only [slotChecks,codeChecks,finTest,refTest,both,either,isEq,isLt,isLe,cmp,stepNat,literal,field,raw,readWord]
  omega

end Ohlc.RecordStore




