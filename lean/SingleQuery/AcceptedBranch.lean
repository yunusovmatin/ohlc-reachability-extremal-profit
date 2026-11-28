import SingleQuery.Branches
set_option autoImplicit false
namespace Ohlc.SingleQuery
open Storage Bit Arena Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier Continuation

attribute [local irreducible] Bridge.vertices metadata configuration nodeAtHeader scoreWork rootAt

def configuredHeaderNodes (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat) (h : QueryHeader (globalWidth I b+1))
    (dim : h.dimension.val=(Bridge.vertices I).length)
    (backed : advance base h≤x.words.size) (space : 22*headerCount h+2<2^(globalWidth I b+1)) :
    BitWork Progress :=
  let config := configuration I b
  let r := nodeAtHeader I b fit id x base h dim backed space config.value (configuration_value I b)
  ⟨r.value,r.bitOperations+config.bitOperations⟩

theorem configured_header_nodes_exact (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat) (a : QueryImage (globalWidth I b+1))
    (shape : QueryShape I (widened_large (global_large I b)) id a)
    (backed : advance base a.hdr≤x.words.size) (space : 22*headerCount a.hdr+2<2^(globalWidth I b+1)) :
    configuredHeaderNodes I b fit id x base a.hdr shape.2.1 backed space =
      storedNodeCheck I b fit id x base a shape backed space := by
  unfold configuredHeaderNodes storedNodeCheck
  exact congrArg (fun r : BitWork Progress => (⟨r.value,r.bitOperations+(configuration I b).bitOperations⟩ : BitWork Progress))
    (node_at_header_exact I b fit id x base a shape backed space (configuration I b).value (configuration_value I b))

theorem original_shape_pass (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trust : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1))
    (here : ParsedHere (widened_large (global_large I b)) id x base a)
    (pass : shapeGate a.hdr (metadata I b fit id).value=true)
    (shape : QueryShape I (widened_large (global_large I b)) id a)
    (backed : advance base a.hdr≤x.words.size) (space : 22*headerCount a.hdr+2<2^(globalWidth I b+1)) :
    queryOne I b fit id x trust base a here =
      finish (fee (parserWidth (globalWidth I b+1))) (metadata I b fit id).bitOperations
        (storedNodeCheck I b fit id x base a shape backed space) (fun _=>scoreWork I b fit id)
        (rootAt x base a.hdr backed space (widened_large (global_large I b)) (metadata I b fit id).value) := by
  unfold queryOne
  exact dif_pos pass

/-- Value-equivalent header consumer with a separately named post-shape body.
    The graph operations are inherited. Their counter still needs an audit. -/
def evaluateHeader (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat) (h : QueryHeader (globalWidth I b+1))
    (backed : advance base h≤x.words.size) (space : 22*headerCount h+2<2^(globalWidth I b+1)) :
    BitWork (Option Weight) :=
  let F := fee (parserWidth (globalWidth I b+1))
  let m := metadata I b fit id
  if gate : shapeGate h m.value=true then
    let dim := (of_decide_eq_true gate).1.trans (metadata_values I b fit id).1
    finish F m.bitOperations (configuredHeaderNodes I b fit id x base h dim backed space)
      (fun _=>scoreWork I b fit id)
      (rootAt x base h backed space (widened_large (global_large I b)) m.value)
  else ⟨none,m.bitOperations+128*F⟩

theorem header_shape_pass (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat) (h : QueryHeader (globalWidth I b+1))
    (pass : shapeGate h (metadata I b fit id).value=true)
    (dim : h.dimension.val=(Bridge.vertices I).length)
    (backed : advance base h≤x.words.size) (space : 22*headerCount h+2<2^(globalWidth I b+1)) :
    evaluateHeader I b fit id x base h backed space =
      finish (fee (parserWidth (globalWidth I b+1))) (metadata I b fit id).bitOperations
        (configuredHeaderNodes I b fit id x base h dim backed space) (fun _=>scoreWork I b fit id)
        (rootAt x base h backed space (widened_large (global_large I b)) (metadata I b fit id).value) := by
  unfold evaluateHeader
  exact dif_pos pass

theorem header_query_exact (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trust : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1))
    (here : ParsedHere (widened_large (global_large I b)) id x base a)
    (backed : advance base a.hdr≤x.words.size) (space : 22*headerCount a.hdr+2<2^(globalWidth I b+1)) :
    evaluateHeader I b fit id x base a.hdr backed space = queryOne I b fit id x trust base a here := by
  by_cases pass : shapeGate a.hdr (metadata I b fit id).value=true
  · have facts : HeaderOK (widened_large (global_large I b)) id a.hdr ∧ a.cells.length=headerCount a.hdr := by
      obtain ⟨rest,p⟩ := here
      exact query_header_facts _ id _ rest a p
    have shape := (shape_gate_exact I b fit id a facts).mp pass
    rw [header_shape_pass I b fit id x base a.hdr pass shape.2.1 backed space,
      original_shape_pass I b fit id x trust base a here pass shape backed space,
      configured_header_nodes_exact I b fit id x base a shape backed space]
  · rw [original_shape_reject I b fit id x trust base a here pass]
    unfold evaluateHeader
    exact dif_neg pass

end Ohlc.SingleQuery






