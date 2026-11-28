import ProvenanceB
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace Ohlc.ProvenancePass
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena ProvenanceB

def units (one : Bool) : Nat := if one then 1 else 0

def cell {n : Nat} (D : Scatter.Matrices n) (one : Bool) (i j : Fin n) : Weight :=
  entries (if one then D.one else D.zero) i j

abbrev Trail (q : Nat) := List (Word q × Code)

inductive Traversed {q : Nat} (H : Heap q) (large : 12<2^q) :
    Word q → Word q → Trail q → Prop
  | nil (p) : Traversed H large p p []
  | cons {p next last packet e trail} :
      NodeRep H p large packet next → decodeCode packet = e →
      Traversed H large next last trail → Traversed H large p last ((p,e)::trail)

theorem traversed_extension {q : Nat} {H J : Heap q} (ext : Extension H J)
    {large : 12<2^q} {p last : Word q} {trail : Trail q}
    (walk : Traversed H large p last trail) : Traversed J large p last trail := by
  induction walk with
  | nil p => exact .nil p
  | cons node code _ ih => exact .cons (node_rep_extension ext _ _ _ _ node) code ih

def Owner (I : Instance) (b : Nat) (c : Component) (pad neg : Bool)
    (H : Heap (globalWidth I b)) (past : Trail (globalWidth I b))
    (one : Bool) (i j : Bridge.Index I) (value owner : Weight) : Prop :=
  match value with
  | .infinity => owner = .infinity
  | .finite gain => ∃ p e packet next,
      owner = .finite (Int.ofNat p.val) ∧ (p,e) ∈ past ∧
      NodeRep H p (global_large I b) packet next ∧ decodeCode packet = e ∧
      Bridge.Legal I c pad e ∧ source I e = Bridge.decode I i ∧
      target I e = Bridge.decode I j ∧ resource e = units one ∧
      Bridge.sign neg (weight I e) = gain

def Owned (I : Instance) (b : Nat) (c : Component) (pad neg : Bool)
    (H : Heap (globalWidth I b)) (past : Trail (globalWidth I b))
    (D P : Scatter.Matrices (Bridge.vertices I).length) : Prop :=
  ∀ one i j, Owner I b c pad neg H past one i j (cell D one i j) (cell P one i j)

theorem owner_extend (I : Instance) (b : Nat) (c : Component) (pad neg : Bool)
    {H J : Heap (globalWidth I b)} (ext : Extension H J)
    {past extra : Trail (globalWidth I b)} {one : Bool} {i j : Bridge.Index I} {w p : Weight}
    (old : Owner I b c pad neg H past one i j w p) :
    Owner I b c pad neg J (past++extra) one i j w p := by
  cases w with
  | infinity => exact old
  | finite gain =>
    obtain ⟨ptr,e,packet,next,eq,mem,rep,dec,legal,src,dst,res,score⟩ := old
    exact ⟨ptr,e,packet,next,eq,List.mem_append_left _ mem,
      node_rep_extension ext _ _ _ _ rep,dec,legal,src,dst,res,score⟩

theorem owned_empty (I : Instance) (b : Nat) (c : Component) (pad neg : Bool)
    (H : Heap (globalWidth I b)) (past : Trail (globalWidth I b)) :
    Owned I b c pad neg H past (Scatter.empty _) (Scatter.empty _) := by
  intro one i j
  cases one <;> simp [Owner,cell,Scatter.empty,entries_tabulate]

theorem cell_transfer {q n : Nat} (D : Scatter.Matrices n) (one r : Bool)
    (i j a b : Fin n) (g : Wire q) :
    cell (transferValue D (.update one i j g)) r a b =
      if r=one ∧ a=i ∧ b=j then choose (cell D r a b) (decodeWire g) else cell D r a b := by
  cases one <;> cases r <;> simp [cell,transferValue,Scatter.set_cell_entry] <;> split <;> simp_all

theorem cell_owner_update {q n : Nat} (P : Scatter.Matrices n) (ptr : Word q)
    (replace one r : Bool) (i j a b : Fin n) (g : Wire q) :
    cell (ownerValue P ptr replace (.update one i j g)) r a b =
      if replace=true ∧ r=one ∧ a=i ∧ b=j then .finite (Int.ofNat ptr.val) else cell P r a b := by
  cases replace <;> cases one <;> cases r <;> simp [cell,ownerValue,Scatter.set_cell_entry]

theorem preference_selects {q n : Nat} (H : Heap q) (refs : Storage.Matrices q)
    (dim : Dimension q n) (D : Scatter.Matrices n) (num : PairRep H refs dim D)
    (one : Bool) (i j : Fin n) (g : Wire q) (gain : Int) (score : decodeWire g = .finite gain) :
    (preference H refs dim (.update one i j g)).value =
      !(preferLeft (cell D one i j) (.finite gain)) := by
  have tag : g.tag.val ≠ 0 := by
    intro eq
    simp [decodeWire,eq] at score
  cases one
  · have old := (num.zero.rows i).contents j
    change decodeWire ⟨H.memory (H.memory refs.zero (payloadOffset dim i)) (tagOffset dim j),
      H.memory (H.memory refs.zero (payloadOffset dim i)) (valueOffset dim j)⟩ = _ at old
    simp [preference,takeNew,readWord,readWire,old,cell,score,tag]
  · have old := (num.one.rows i).contents j
    change decodeWire ⟨H.memory (H.memory refs.one (payloadOffset dim i)) (tagOffset dim j),
      H.memory (H.memory refs.one (payloadOffset dim i)) (valueOffset dim j)⟩ = _ at old
    simp [preference,takeNew,readWord,readWire,old,cell,score,tag]

def Describes (I : Instance) (b : Nat) (c : Component) (pad neg : Bool) (e : Code) :
    Transfer (globalWidth I b) (Bridge.vertices I).length → Prop
  | .skip => ¬ Bridge.Legal I c pad e
  | .update one i j g =>
      Bridge.Legal I c pad e ∧ source I e = Bridge.decode I i ∧
      target I e = Bridge.decode I j ∧ resource e = units one ∧
      decodeWire g = .finite (Bridge.sign neg (weight I e))

theorem instruction_describes (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) (e : Code) (fields : CodeFields I e) :
    Describes I b c pad neg e
      (Arena.compileBits I b fit (buildCache I).value c pad neg (Bridge.vertices I) rfl e fields).value := by
  rw [Arena.compile_bits_value]
  unfold Storage.instruction
  dsimp only
  split
  · rename_i allowed
    have legal := (evaluate_bits_legal I (buildCache I).value c pad e).mp allowed
    have ef := edge_fields I (buildCache I).value c pad e
    have src := lookup_bits_decodes I b (Bridge.vertices I)
      (evaluateBits I (buildCache I).value c pad e).value.origin
      (by rw [evaluate_bits_value,ef.1]; exact (Bridge.vertex_mem I _).mpr (Bridge.legal_source I c pad e legal))
    have dst := lookup_bits_decodes I b (Bridge.vertices I)
      (evaluateBits I (buildCache I).value c pad e).value.destination
      (by rw [evaluate_bits_value,ef.2.1]; exact (Bridge.vertex_mem I _).mpr (Bridge.legal_target I c pad e legal))
    simp only [Describes,decode_encode_weight]
    refine ⟨legal,?_,?_,?_,?_⟩
    · exact ((congrArg (fun data => data.origin) (evaluate_bits_value I (buildCache I).value c pad e)).trans ef.1).symm.trans src.symm
    · exact ((congrArg (fun data => data.destination) (evaluate_bits_value I (buildCache I).value c pad e)).trans ef.2.1).symm.trans dst.symm
    · rw [evaluate_bits_value,ef.2.2.1]
      cases e <;> rfl
    · rw [evaluate_bits_value,ef.2.2.2]
  · rename_i denied
    exact fun legal => denied ((evaluate_bits_legal I (buildCache I).value c pad e).mpr legal)

theorem ownership_step (I : Instance) (b : Nat) (c : Component) (pad neg : Bool)
    {H J : Heap (globalWidth I b)} (ext : Extension H J) (past : Trail (globalWidth I b))
    (ptr : Word (globalWidth I b)) (e : Code) (packet : CodePacket (globalWidth I b))
    (next : Word (globalWidth I b)) (node : NodeRep H ptr (global_large I b) packet next)
    (dec : decodeCode packet=e) (refs : Storage.Matrices (globalWidth I b))
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length)
    (D P : Scatter.Matrices (Bridge.vertices I).length) (num : PairRep H refs dim D)
    (owned : Owned I b c pad neg H past D P)
    (t : Transfer (globalWidth I b) (Bridge.vertices I).length)
    (describes : Describes I b c pad neg e t) :
    Owned I b c pad neg J (past++[(ptr,e)]) (transferValue D t)
      (ownerValue P ptr (preference H refs dim t).value t) := by
  intro r a z
  cases t with
  | skip => exact owner_extend I b c pad neg ext (owned r a z)
  | update one i j g =>
    obtain ⟨legal,src,dst,res,score⟩ := describes
    rw [cell_transfer,cell_owner_update,preference_selects H refs dim D num one i j g _ score]
    by_cases same : r=one ∧ a=i ∧ z=j
    · obtain ⟨rfl,rfl,rfl⟩ := same
      simp only [and_true,if_true]
      rw [score,←prefer_left_choose]
      cases old : preferLeft (cell D r a z) (.finite (Bridge.sign neg (weight I e))) with
      | true =>
        simp only [Bool.not_true,Bool.false_eq_true,if_true,if_false]
        exact owner_extend I b c pad neg ext (owned r a z)
      | false =>
        simp only [Bool.not_false,Bool.false_eq_true,if_true,if_false]
        exact ⟨ptr,e,packet,next,rfl,List.mem_append_right _ List.mem_cons_self,
          node_rep_extension ext _ _ _ _ node,dec,legal,src,dst,res,rfl⟩
    · rw [if_neg same,if_neg (fun h => same h.2)]
      exact owner_extend I b c pad neg ext (owned r a z)

end Ohlc.ProvenancePass
