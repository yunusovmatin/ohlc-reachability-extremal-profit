import StoredNodes.Polynomial
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys NodePass

theorem decode_dimension {w n m d : Nat} (large : 12<2^w) (eq : n=m)
    (packets : List (SlotPacket w)) (cells : List (Cell n))
    (ok : decodeCells large n d packets=some cells) :
    decodeCells large m d packets=some (cast (congrArg (fun n => List (Cell n)) eq) cells) := by
  subst m
  exact ok

theorem parsed_decodes {w : Nat} (I : Instance) (large : 12<2^w) (id : Fin 10)
    (words rest : List (Word w)) (a : QueryImage w)
    (parsed : takePackedQuery large id words=some (a,rest)) (shape : QueryShape I large id a) :
    ∃ cells : List (Cell (Bridge.vertices I).length),
      decodeCells large (Bridge.vertices I).length a.hdr.stages.val a.cells=some cells := by
  unfold takePackedQuery at parsed
  cases block : (takeBlock 15 words).value with
  | none => simp [block] at parsed
  | some p =>
    rcases p with ⟨front,tail⟩
    rw [block] at parsed
    dsimp only at parsed
    cases header : headerOfFields front with
    | none => simp [header] at parsed
    | some h =>
      by_cases ok : HeaderOK large id h
      · simp only [header,if_pos ok] at parsed
        cases slots : takePackedSlots ((h.stages.val+2)*(h.dimension.val*h.dimension.val)) tail with
        | none => simp [slots] at parsed
        | some p =>
          rcases p with ⟨nodes,left⟩
          rw [slots] at parsed
          dsimp only at parsed
          split at parsed
          · rename_i present
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj parsed)
            have n : h.dimension.val=(Bridge.vertices I).length := shape.2.1
            cases e : decodeCells large h.dimension.val h.stages.val nodes with
            | none => simp [e] at present
            | some cells =>
              exact ⟨cast (congrArg (fun n => List (Cell n)) n) cells,decode_dimension large n nodes cells e⟩
          · cases parsed
      · simp [header,ok] at parsed

theorem look_present_fits {w n d : Nat} (large : 12<2^w) (packets : List (SlotPacket w))
    (cells : List (Cell n)) (decoded : decodeCells large n d packets=some cells)
    (k : Ref n) (node : Node n (Ref n)) (found : decodedLookup d cells k=some (some node)) :
    NodeFits w node ∧ InstructionStages d node.instruction := by
  have all := (decoded_pool_fields large packets cells decoded).2
  apply all
  unfold decodedLookup at found
  split at found
  · obtain ⟨h,v⟩ := List.getElem?_eq_some_iff.mp found
    rw [←v]
    exact List.getElem_mem _
  · cases found

theorem checked_join_operands {w n d : Nat} (large : 12<2^w) (packets : List (SlotPacket w))
    (cells : List (Cell n)) (decoded : decodeCells large n d packets=some cells)
    (l r : Ref n) (a b : Node n (Ref n))
    (left : decodedLookup d cells l=some (some a)) (right : decodedLookup d cells r=some (some b)) :
    a.count+b.count<2^(w+1) ∧ (a.gain+b.gain).natAbs<2^(w+1) :=
  join_operand_width a b (look_present_fits large packets cells decoded l a left).1
    (look_present_fits large packets cells decoded r b right).1

theorem checked_leaf_operands {w n d : Nat} (large : 12<2^w) (packets : List (SlotPacket w))
    (cells : List (Cell n)) (decoded : decodeCells large n d packets=some cells)
    (k : Ref n) (node : Node n (Ref n)) (found : decodedLookup d cells k=some (some node))
    (e : Code) (code : node.instruction=.edge e) : CodeFits w e := by
  have fit := (look_present_fits large packets cells decoded k node found).1.2.2
  rw [code] at fit
  exact fit

theorem accepted_prefix {n : Nat} (f : Ref n → Bool) (ks : List (Ref n)) (j : Nat)
    (before : j<visitedBy f ks) : (ks.take j).all f=true := by
  induction ks generalizing j with
  | nil => simp [visitedBy] at before
  | cons k ks ih =>
    cases j with
    | zero => rfl
    | succ j =>
      by_cases yes : f k=true
      · have rem : j<visitedBy f ks := by simp only [visitedBy,if_pos yes] at before; omega
        simp [yes,ih j rem]
      · simp only [visitedBy,if_neg yes] at before
        omega

theorem rejected_at_last_visit {n : Nat} (f : Ref n → Bool) (ks : List (Ref n))
    (bad : ks.all f=false) : (ks.map f)[visitedBy f ks-1]?=some false := by
  induction ks with
  | nil => cases bad
  | cons k ks ih =>
    cases first : f k with
    | false => simp [first,visitedBy]
    | true =>
      have tail : ks.all f=false := by simpa only [List.all_cons,first,Bool.true_and] using bad
      have mem := ih tail
      have nz : 0<visitedBy f ks := by
        cases ks with
        | nil => cases tail
        | cons x xs => simp only [visitedBy]; split <;> omega
      have step : 1+visitedBy f ks-1=(visitedBy f ks-1)+1 := by omega
      simp only [visitedBy,first,if_true,step,List.map_cons,List.getElem?_cons_succ,mem]

end Ohlc.StoredNodes

