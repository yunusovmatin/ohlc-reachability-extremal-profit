import ParserRepair.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier

/-- Every returned packet field is exactly the word at its verified physical
    address. The specification also supplies the frame's exact ending offset. -/
theorem physical_query_frame {w : Nat} (x : External w) (trusted : BoundaryOK x)
    (large : 12<2^w) (cap : Nat) (eq : cap=2^w) (i : Fin 10) (base : Nat)
    (a : QueryImage w) (pass : (queryAt x.words large cap eq i base).value=some a) :
    ParsedHere large i x base a ∧ advance base a.hdr≤x.words.size ∧
    advance base a.hdr<2^w ∧ a.cells.length=headerCount a.hdr ∧
    ∀ j : Fin (22*a.cells.length), ∃ physical : Fin x.words.size,
      physical.val=base+15+j.val ∧ physical.val<2^w ∧
      (arrayWord x.words physical).value=
        (a.cells.flatMap slotFields)[j.val]'(by rw [payload_length]; exact j.isLt) := by
  rw [query_at_value] at pass
  cases e : takePackedQuery large i (x.words.toList.drop base) with
  | none => simp only [e,Option.map_none] at pass; cases pass
  | some p =>
    obtain ⟨img,rest⟩ := p
    have he : img=a := Option.some.inj (by simpa only [e,Option.map_some] using pass)
    subst img
    have here : ParsedHere large i x base a := ⟨rest,e⟩
    have ext := query_addresses x trusted large base i a here
    have len := (query_header_facts large i _ rest a e).2
    refine ⟨here,ext.1,ext.2.1,len,?_⟩
    intro j
    have hj : j.val<22*headerCount a.hdr := by rw [←len]; exact j.isLt
    have mem := ext.2.2.1 j.val hj
    refine ⟨⟨base+15+j.val,mem.1⟩,rfl,mem.2,?_⟩
    exact array_pool_slice x.words base large i a rest e j

theorem scratch_address_space {w : Nat} (x : External w) (trusted : BoundaryOK x)
    (large : 12<2^w) : 4096*(x.words.size+1)<2^parserWidth w := by
  have size := trusted.2.2
  rw [trusted.2.1] at size
  have pos : 1≤w := by
    cases w with
    | zero => simp at large
    | succ w => omega
  calc
    4096*(x.words.size+1)<4096*2^w := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
    _=2^(w+12) := by rw [Nat.pow_add,Nat.mul_comm]
    _≤2^parserWidth w := Nat.pow_le_pow_right (by decide) (by unfold parserWidth; omega)

/-- The field buffer for each bounded read contains exactly the requested
    number of words and every read address fits the source allocation. -/
theorem fixed_field_buffer {w : Nat} (x : External w) (trusted : BoundaryOK x)
    (k base : Nat) (h : base+k≤x.words.size) (limit : k≤22) :
    let record := (readBlock x.words k base h).value
    record.length=k ∧ record.length≤22 ∧
    ∀ j : Fin k, ∃ loc : Fin x.words.size,
      loc.val=base+j.val ∧ loc.val<2^w ∧
      record[j.val]?=some (arrayWord x.words loc).value := by
  have len := block_word_count x.words k base h
  dsimp only
  refine ⟨len,by omega,?_⟩
  intro j
  have addr := block_address x trusted k base h j
  refine ⟨⟨base+j.val,addr.1⟩,rfl,addr.2,?_⟩
  have jl := j.isLt
  rw [read_block_value,List.getElem?_eq_getElem (by
    rw [List.length_take,List.length_drop,Array.length_toList,Nat.min_eq_left (by omega)]
    exact jl),List.getElem_take,List.getElem_drop,Array.getElem_toList]
  rfl

end Ohlc.ParserRepair



