import ParserRepair.Slots
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier

/-- Independent finite cursor scan. It carries no packed or decoded list
    between slots. Only the currently read fixed-size record is decoded. -/
def scanSyntax {w : Nat} (a : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) (n d : Nat) :
    (k base : Nat) → base+22*k≤a.size → Nat → BitWork Bool
  | 0,_,_,cost => ⟨true,cost+16*fee (parserWidth w)⟩
  | k+1,base,h,cost =>
    let block := readBlock a 22 base (by omega)
    let nextCost := cost+block.bitOperations+2048*fee (parserWidth w)
    match slotOfFields block.value with
    | none => ⟨false,nextCost⟩
    | some p =>
      if (decodeBound large cap eq n d p).isSome then
        scanSyntax a large cap eq n d k (base+22) (by omega) nextCost
      else ⟨false,nextCost⟩

theorem scan_syntax_correspondence {w : Nat} (a : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) (n d k base : Nat) (h : base+22*k≤a.size) (start : Nat) :
    let scan := scanSlots a large cap eq n d k base h
    scanSyntax a large cap eq n d k base h start=⟨scan.value.isSome,start+scan.bitOperations⟩ := by
  induction k generalizing base start with
  | zero => rfl
  | succ k ih =>
    simp only [scanSyntax,scanSlots]
    cases slotOfFields (readBlock a 22 base (by omega)).value with
    | none => simp only [Option.isSome_none,Nat.add_assoc]
    | some p =>
      cases e : (decodeBound large cap eq n d p).isSome
      · simp only [e,Bool.false_eq_true,if_false,Option.isSome_none,Nat.add_assoc]
      · simp only [e,Bool.true_eq,if_true,ih,Option.isSome_map,Nat.add_assoc]

theorem scan_syntax_exact {w : Nat} (a : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) (n d k base : Nat) (h : base+22*k≤a.size)
    (ps : List (SlotPacket w)) (rest : List (Word w))
    (source : takePackedSlots k (a.toList.drop base)=some (ps,rest)) :
    (scanSyntax a large cap eq n d k base h 0).value=(cellsSyntaxWork large n d ps).value := by
  rw [scan_syntax_correspondence]
  dsimp only
  rw [scan_slots_value,source]
  simp only [validSlots,Option.bind_some,cells_syntax_value]
  cases (decodeCells large n d ps).isSome <;> rfl

theorem scan_syntax_cost {w : Nat} (a : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) (n d k base : Nat) (h : base+22*k≤a.size) (start : Nat) :
    (scanSyntax a large cap eq n d k base h start).bitOperations≤
      start+(2434*k+16)*fee (parserWidth w) := by
  rw [scan_syntax_correspondence]
  exact Nat.add_le_add_left (scan_slots_cost a large cap eq n d k base h) start

theorem scan_cursor {w : Nat} (x : External w) (boundary : BoundaryOK x)
    (base k : Nat) (h : base+22*k≤x.words.size) (step : Nat) (le : step≤k) :
    base+22*step≤x.words.size ∧ base+22*step<2^w ∧ k-step<2^w ∧
    (step<k → ∀ j<22, base+22*step+j<x.words.size ∧ base+22*step+j<2^w) := by
  have cap := boundary.2.2
  rw [boundary.2.1] at cap
  refine ⟨by omega,by omega,by omega,?_⟩
  intro lt j hj
  omega

theorem block_word_count {w : Nat} (x : Array (Word w)) (k base : Nat) (h : base+k≤x.size) :
    (readBlock x k base h).value.length=k := by
  rw [read_block_value,List.length_take,List.length_drop,Array.length_toList,Nat.min_eq_left (by omega)]

end Ohlc.ParserRepair



