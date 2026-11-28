import CompleteVerifier.Root
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
namespace Ohlc.CompleteVerifier
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical
attribute [local irreducible] Bridge.vertices metadata storedNodeCheck scoreWork copyQuery rootStored

def ParsedHere {w : Nat} (large : 12<2^w) (id : Fin 10)
    (x : External w) (base : Nat) (a : QueryImage w) : Prop :=
  ∃ rest, takePackedQuery large id (x.words.toList.drop base)=some (a,rest)

theorem physically_backed {w : Nat} {large : 12<2^w} {id : Fin 10}
    {x : External w} {base : Nat} {a : QueryImage w} (here : ParsedHere large id x base a) :
    base+15+22*headerCount a.hdr≤x.words.size := by
  obtain ⟨rest,h⟩ := here
  rw [←(query_header_facts large id _ rest a h).2]
  exact pool_backed x.words base large id a rest h

def rootAt {w q : Nat} (x : External w) (base : Nat) (a : QueryHeader w)
    (backed : base+15+22*headerCount a≤x.words.size) (space : 22*headerCount a+2<2^w)
    (large : 12<2^w) (data : Meta q) (raw : Weight) : BitWork Bool :=
  let pool := copyQuery x base a backed space large
  let check := rootStored pool.heap pool.value space large data.count.val a.stages.val data a.terminal raw
  ⟨check.value,pool.bitOperations+check.bitOperations+32*fee (parserWidth w)⟩

theorem root_at_value {w q n : Nat} (x : External w) (base : Nat)
    (a : QueryHeader w) (backed : base+15+22*headerCount a≤x.words.size)
    (space : 22*headerCount a+2<2^w) (large : 12<2^w)
    (data : Meta q) (raw : Weight) (lookup : Ref n → Cell n)
    (i j : Fin n) (budget : Nat) (count : data.count.val=n)
    (start : data.start.val=i.val) (finish : data.finish.val=j.val) (units : data.units.val=budget)
    (point : let pool := copyQuery x base a backed space large
      ∀ r, (poolLookup pool.heap pool.value space large a.stages.val r).value.join=lookup r) :
    (rootAt x base a backed space large data raw).value=
      rootSemantic lookup i j budget (parseRoot large n a.stages.val a.terminal) raw := by
  unfold rootAt
  dsimp only at point ⊢
  rw [root_dimension_cast _ _ _ _ _ _ _ count]
  exact root_stored_value _ _ _ _ _ _ _ _ point _ _ _ start finish units

def queryOne (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (here : ParsedHere (widened_large (global_large I b)) id x base a) :
    BitWork (Option Weight) :=
  let large := widened_large (global_large I b)
  let F := fee (parserWidth (globalWidth I b+1))
  let m := metadata I b fit id
  if gate : shapeGate a.hdr m.value=true then
    let shape := (shape_gate_exact I b fit id a (by
      obtain ⟨rest,h⟩ := here
      exact query_header_facts large id _ rest a h)).mp gate
    let backed := physically_backed here
    let space := pool_space x trusted base _ backed
    let nodes := storedNodeCheck I b fit id x base a shape backed space
    if nodes.value.accepted then
      let score := scoreWork I b fit id
      let root := rootAt x base a.hdr backed space large m.value score.value
      ⟨if root.value then some score.value else none,
        m.bitOperations+nodes.bitOperations+score.bitOperations+root.bitOperations+128*F⟩
    else ⟨none,m.bitOperations+nodes.bitOperations+128*F⟩
  else ⟨none,m.bitOperations+128*F⟩

theorem query_one_value (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (here : ParsedHere (widened_large (global_large I b)) id x base a) :
    (queryOne I b fit id x trusted base a here).value=
      if queryCheck I (widened_large (global_large I b)) id a (scoreAt I b fit id) then
        some (scoreAt I b fit id) else none := by
  obtain ⟨rest,parsed⟩ := here
  let large := widened_large (global_large I b)
  have gates := shape_gate_exact I b fit id a (query_header_facts large id _ rest a parsed)
  unfold queryOne
  dsimp only
  split
  · rename_i gate
    have shape := gates.mp gate
    have core := configured_node_pass_root I b fit id x trusted base a rest parsed shape
    dsimp only at core
    obtain ⟨cells,dec,_,check,_,_,_,_,_,point,_⟩ := core.2.2.2.2.2.2.2.2.2.2.2.2
    unfold queryCheck
    rw [if_pos shape]
    dsimp only
    rw [dec]
    simp only [check]
    have metaEq := metadata_values I b fit id
    have root := root_at_value x base a.hdr (physically_backed (show ParsedHere large id x base a from ⟨rest,parsed⟩)) (pool_space x trusted base _ (physically_backed (show ParsedHere large id x base a from ⟨rest,parsed⟩))) large (metadata I b fit id).value (scoreWork I b fit id).value
      (decodedNode a.hdr.stages.val cells) (Bridge.sourceIndex I)
      (Bridge.terminalIndex I (TenStore.componentAt id)) (budget I.params (TenStore.componentAt id))
      metaEq.1 metaEq.2.1 metaEq.2.2.1 metaEq.2.2.2
      (fun r => (congrArg Option.join (point r)).trans rfl)
    cases p : checkDecodedNodes I (TenStore.componentAt id) true (TenStore.signAt id) a.hdr.stages.val cells
    · cases h : parseRoot large (Bridge.vertices I).length a.hdr.stages.val a.hdr.terminal <;>
        simp only [p,h,Bool.false_eq_true,if_false,Bool.false_and]
    · simp only [Bool.true_eq,if_true]
      rw [root,score_work_value]
      cases h : parseRoot large (Bridge.vertices I).length a.hdr.stages.val a.hdr.terminal with
      | none => rfl
      | some r => cases r <;> simp only [p,Bool.true_and,rootSemantic]
  · rename_i gate
    rw [queryCheck,if_neg (fun shape => gate (gates.mpr shape))]
    rfl

end Ohlc.CompleteVerifier






