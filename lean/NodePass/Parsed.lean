import NodePass.Cost
import NodePass.Widths
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.NodePass
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier

theorem decoded_pool_fields {w n d : Nat} (large : 12<2^w) (ps : List (SlotPacket w))
    (cells : List (Cell n)) (ok : decodeCells large n d ps=some cells) :
    cells.length=ps.length ∧
      ∀ v, some v∈cells → NodeFits w v ∧ InstructionStages d v.instruction := by
  induction ps generalizing cells with
  | nil =>
    cases ok
    exact ⟨rfl,by simp⟩
  | cons p ps ih =>
    cases head : decodeSlot large n d p with
    | none => simp [decodeCells,head] at ok
    | some u =>
      cases tail : decodeCells large n d ps with
      | none => simp [decodeCells,head,tail] at ok
      | some us =>
        have out := Option.some.inj (show some (u::us)=some cells by simpa only
          [decodeCells,head,tail,Option.map_some] using ok)
        subst cells
        obtain ⟨len,fits⟩ := ih us tail
        refine ⟨by simp only [List.length_cons,len], ?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with he | ht
        · rw [←he] at head
          exact decoded_node_width large p v head
        · exact fits v ht

theorem original_word_covers_front (I : Instance) (b : Nat) :
    combinedWidth I b≤globalWidth I b+1 := by
  unfold globalWidth
  omega

/-- Scope of the measured counter at the actual decoded-node boundary.
    No semantic validity of nodes or roots is required. -/
theorem parsed_node_pass (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (a : QueryImage (globalWidth I b+1))
    (shape : QueryShape I (widened_large (global_large I b)) id a)
    (cells : List (Cell (Bridge.vertices I).length))
    (ok : decodeCells (widened_large (global_large I b)) (Bridge.vertices I).length
       a.hdr.stages.val a.cells=some cells) :
    let w := globalWidth I b+1
    let c := TenStore.componentAt id
    let neg := TenStore.signAt id
    let d := a.hdr.stages.val
    let work := frontNodes I b c true neg w d cells
    work.value=checkDecodedNodes I c true neg d cells ∧
    (∀ v, some v∈cells → NodeFits w v ∧ InstructionStages d v.instruction) ∧
    work.bitOperations≤1000000000000*(N I+1+w+w+a.cells.length+1)^6 := by
  dsimp only
  obtain ⟨len,fields⟩ := decoded_pool_fields _ a.cells cells ok
  have cs := shape.2.2.2
  rw [shape.2.1] at cs
  rw [←len] at cs
  refine ⟨front_nodes_value I b fit _ _ _ _ _ _,fields,?_⟩
  have bound := front_nodes_polynomial I b fit (TenStore.componentAt id) true
    (TenStore.signAt id) (globalWidth I b+1) a.hdr.stages.val cells cs
  rw [len] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by have h := original_word_covers_front I b; omega) 6))

theorem measured_key_width {n w : Nat} (d : Word w) (rs : Vector Nat n)
    (dim : n<2^w) (key : Ref n)
    (mem : key∈(keysWork (parserWidth w) rs d.val).value) :
    RefFits w key ∧ InStages d.val key ∧ cellIndex d.val key<2^parserWidth w := by
  rw [keys_work_value] at mem
  have stage := generated_key_stage (fun i => rs[i]) d.val key mem
  refine ⟨?_,stage,cell_index_width d dim key stage⟩
  cases key with
  | inl k => trivial
  | inr t =>
    rcases t with ⟨i,j,k⟩
    exact Nat.lt_trans stage d.isLt

end Ohlc.NodePass



