import WitnessCertificate.Slots
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.WitnessCertificate
open Storage Bit Arena Weighted Tropical Witness WitnessSchedule WitnessConstruction MatrixStore

theorem wide_nat {q : Nat} (x : Word q) : x.val<2^(q+1) := by
  have pos := Nat.two_pow_pos q
  have h := x.isLt
  change x.val<2^q at h
  rw [Nat.pow_succ]
  omega

theorem dimension_wide {q n : Nat} (dim : Dimension q n) : n<2^(q+1) := by
  unfold Dimension at dim
  rw [Nat.pow_succ]
  omega

theorem widened_large {q : Nat} (large : 12<2^q) : 12<2^(q+1) := by
  rw [Nat.pow_succ]
  omega

theorem finite_decode_width {q : Nat} (p : Wire q) :
    (Arena.finiteDecode p).natAbs<2^(q+1) := by
  cases s : decodeWire p with
  | infinity => simp [Arena.finiteDecode,s,Nat.two_pow_pos]
  | finite z => simpa only [Arena.finiteDecode,s] using finite_wire_width p z s

theorem encoded_live_width {q : Nat} (p : CodePacket q) :
    (livePeak (encodedLive p)).natAbs<2^(q+1) := by
  unfold encodedLive
  split
  · simp [livePeak,Nat.two_pow_pos]
  · exact finite_decode_width p.peak

theorem read_code_packet_width {q : Nat} (large : 12<2^q) (p : CodePacket q) :
    CodeFits (q+1) (decodeCode p) := by
  have i := wide_nat p.index
  have l := encoded_live_width p
  have r := finite_decode_width p.finalPeak
  have small : 2<2^(q+1) := by have h := widened_large large; omega
  have t (x : Terminal) : terminalNumber x<2^(q+1) := by cases x <;> simp only [terminalNumber] <;> omega
  unfold decodeCode
  split
  all_goals
    first
    | exact ⟨i,l,r⟩
    | exact ⟨i,l,Nat.two_pow_pos _⟩
    | exact ⟨i,Nat.two_pow_pos _,r⟩
    | exact ⟨i,Nat.two_pow_pos _,Nat.two_pow_pos _⟩
    | exact ⟨Nat.two_pow_pos _,l,Nat.two_pow_pos _⟩
    | exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,Nat.two_pow_pos _⟩
    | exact ⟨t (numberTerminal p.index.val),Nat.two_pow_pos _,Nat.two_pow_pos _⟩

theorem read_code_node_width {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) :
    CodeFits (q+1) (readCodeNode H large ptr).value.1 := by
  dsimp only [readCodeNode]
  exact read_code_packet_width large _

theorem read_cell_finite_width {q n : Nat} (H : Heap q) (a : Word q) (dim : Dimension q n)
    (i j : Fin n) (g : Int) (eq : (readCell H a dim i j).value=.finite g) :
    Fits (q+1) (.finite g) := by
  dsimp only [readCell] at eq
  exact finite_wire_width _ _ eq

theorem leaf_fit {q n : Nat} (H : Heap q) (large : 12<2^q) (rs ps : Matrices q)
    (dim : Dimension q n) (one : Bool) (i j : Fin n) (ptr : Word q) (e : Code) (g : Int)
    (h : (ProvenancePass.readLeaf H large rs ps dim one i j).value=some (ptr,e,g)) :
    CodeFits (q+1) e ∧ Fits (q+1) (.finite g) := by
  let a := if one then rs.one else rs.zero
  let o := if one then ps.one else ps.zero
  let p := (readEncoded H o dim i j).value
  cases eq : (readCell H a dim i j).value with
  | infinity =>
    change (readCell H (if one then rs.one else rs.zero) dim i j).value=.infinity at eq
    simp [ProvenancePass.readLeaf,eq] at h
  | finite z =>
    have zEq : (readCell H (if one then rs.one else rs.zero) dim i j).value=.finite z := eq
    by_cases tag : p.tag.val=1
    · have tag' : (readEncoded H (if one then ps.one else ps.zero) dim i j).value.tag.val=1 := tag
      simp only [ProvenancePass.readLeaf,zEq,tag',if_true,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨_,rfl,rfl⟩ := h
      exact ⟨read_code_node_width H large _,read_cell_finite_width H a dim i j z eq⟩
    · have tag' : ¬ (readEncoded H (if one then ps.one else ps.zero) dim i j).value.tag.val=1 := tag
      simp only [ProvenancePass.readLeaf,zEq,tag',if_false] at h
      cases h

theorem family_width {q n : Nat} (x : Option (Word q)) (i j : Fin n) :
    RefFits (q+1) (familyKey (x.map Fin.val) i j) := by
  cases x with
  | none => trivial
  | some p => exact wide_nat p

theorem zero_edge_width {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (p : Word q)
    (dim : Dimension q n) (i j : Fin n) (x : Witness.Node n (Ref n))
    (h : (readZeroEdge H large sp p dim i j).value.map (Witness.Node.mapRefs Sum.inl)=some x) :
    NodeFits (q+1) x := by
  dsimp only [readZeroEdge] at h
  rw [Option.map_map,Option.map_eq_some_iff] at h
  obtain ⟨⟨ptr,e,g⟩,read,eq⟩ := h
  subst x
  obtain ⟨code,gain⟩ := leaf_fit H large _ _ dim false i j ptr e g read
  exact ⟨Nat.two_pow_pos _,gain,code⟩

theorem zero_path_width {q n : Nat} (H : Heap q) (p z : Word q)
    (dim : Dimension q n) (i j : Fin n) (x : Witness.Node n (Ref n))
    (h : (readPath H p z dim i j).value.map (Witness.Node.mapRefs Sum.inl)=some x) :
    NodeFits (q+1) x := by
  dsimp only [readPath] at h
  split at h
  · rename_i ord gain eq0 eq1
    split at h
    · cases h
      exact ⟨Nat.two_pow_pos _,read_cell_finite_width H z dim i j _ eq1,True.intro,True.intro⟩
    · split at h
      · cases h
        exact ⟨Nat.two_pow_pos _,read_cell_finite_width H z dim i j _ eq1,True.intro⟩
      · cases h
  · cases h

theorem unit_width {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (p : Word q)
    (dim : Dimension q n) (i j : Fin n) (x : Witness.Node n (Ref n))
    (h : (readUnit H large sp p dim i j).value=some x) : NodeFits (q+1) x := by
  dsimp only [readUnit] at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨ptr,e,g⟩,read,eq⟩ := h
  subst x
  obtain ⟨code,gain⟩ := leaf_fit H large _ _ dim true i j ptr e g read
  exact ⟨wide_nat _,gain,code⟩

theorem join_width {q n : Nat} (H : Heap q) (z m : Word q) (a b : Option (Word q)) (cnt : Word q)
    (dim : Dimension q n) (i j : Fin n) (x : Witness.Node n (Ref n))
    (h : (readJoin H z m a b cnt dim i j).value=some x) : NodeFits (q+1) x := by
  dsimp only [readJoin] at h
  split at h
  · rename_i k gain e0 e1
    split at h
    · cases h
      exact ⟨wide_nat cnt,read_cell_finite_width H z dim i j _ e1,family_width a _ _,family_width b _ _⟩
    · cases h
  · cases h

theorem layer_width {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (p : Word q)
    (dim : Dimension q n) (i j : Fin n) (x : Witness.Node n (Ref n))
    (h : (readLayer H large sp p dim i j).value=some x) : NodeFits (q+1) x := by
  dsimp only [readLayer] at h
  split at h
  · exact unit_width H large sp p dim i j x h
  · split at h
    · dsimp only at h
      split at h
      · cases h
        exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,True.intro⟩
      · cases h
    · exact join_width H _ _ _ _ _ dim i j x h

end Ohlc.WitnessCertificate
