import PostShape.Lifetime
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
namespace Ohlc.PostShape
open Weighted Storage Bit Arena Tropical CompleteVerifier GuardedVerifier RecordStore ParserRepair
open Continuation SingleQuery WitnessCertificate StoredNodes
attribute [local irreducible] readStored readOptional queryArenaHistory queryOne scale

/-- Complete single-query theorem on a physically backed parser handoff. The
    query image specifies the buffer contents and is absent from execution. -/
theorem installed_single_query_root (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (trust : BoundaryOK x) (base : Nat) (a : QueryImage (globalWidth I b+1))
    (here : ParsedHere (widened_large (global_large I b)) id x base a)
    (read : (Continuation.readQuery H d (2^(globalWidth I b+1)) rfl id).value=
      some ⟨a.hdr,base,advance base a.hdr⟩) :
    let out := readStored I b fit id x H d
    let result := readOptional out.heap (widthPlusThreeLarge I b) out.value
    let backed := physically_backed here
    let space := pool_space x trust base _ backed
    result.value=(queryOne I b fit id x trust base a here).value ∧
    result.value=(if queryCheck I (widened_large (global_large I b)) id a (scoreAt I b fit id) then
      some (scoreAt I b fit id) else none) ∧
    out.value.val<out.heap.next ∧ out.heap.next<2^(globalWidth I b+3) ∧
    out.heap.allocatedWords=5 ∧
    out.bitOperations+result.bitOperations≤2000000000000000000*(N I+(globalWidth I b+1)+x.words.size+2)^9 ∧
    queryArenaHistory I b fit id x base a.hdr backed space≤1000000*(scale I b x)^7 ∧
    (∀ address : Address (globalWidth I b+3),
      decodeAddress (globalWidth I b+3) (encodeAddress address).1 (encodeAddress address).2=some address ∧
      natWidth (encodeAddress address).1+natWidth (encodeAddress address).2≤2*(globalWidth I b+3)) := by
  dsimp only
  obtain ⟨sem,live,space,words,work⟩ := stored_single_query_root I b fit id x H d trust base a here read
  exact ⟨sem,sem.trans (query_one_value I b fit id x trust base a here),live,space,words,work,
    query_arena_history_bound I b fit id x trust base a here,fun addr=>
    ⟨decode_encode_address addr,address_width (by omega) addr⟩⟩

end Ohlc.PostShape
