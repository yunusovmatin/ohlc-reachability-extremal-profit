import StoredNodes.Execute
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys NodePass
open CandidateArena StoredPreparation RankedStore MatrixStore
attribute [local irreducible] Bridge.vertices graphInput actualOrder StoredPreparation.prepare

theorem selected_trace (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (a : QueryImage (globalWidth I b+1)) (shape : QueryShape I (widened_large (global_large I b)) id a)
    (words rest : List (Word (globalWidth I b+1)))
    (parsed : takePackedQuery (widened_large (global_large I b)) id words=some (a,rest))
    (out : Action (globalWidth I b) (Word (globalWidth I b)))
    (agree : out=actualOrder I b fit (TenStore.componentAt id) (TenStore.signAt id))
    (valid : Valid out.heap (global_large I b)
      (global_dimension I b (Bridge.vertices I).length (CanonicalArena.canonical_size I))
      out.value (Bridge.vertices I).length) :
    let w := globalWidth I b+1
    let keys := (keysWork (parserWidth w) (labels (zeroRank I)) a.hdr.stages.val).value
    let step := selectedStep I b id a shape out valid
    keys.length=headerCount a.hdr ∧
    ∃ last cost, Emits step a.hdr.stages.val (zeroWord (parserWidth w)) keys last cost ∧
      last.val=headerCount a.hdr ∧
      (StoredPreparation.prepare I b fit (TenStore.componentAt id) true (TenStore.signAt id)).bitOperations+
        out.bitOperations+cost≤100000000000000000*(N I+1+w+words.length+1)^7 := by
  subst out
  dsimp only
  have source := actual_stream_root I b fit id a shape words rest parsed
  obtain ⟨_,_,_,_,_,len,_,_,last,cost,finish,trace,_,charged⟩ := source
  exact ⟨len.trans (shape_header_count I _ id a shape),last,cost,trace,
    finish.trans (shape_header_count I _ id a shape),charged⟩

theorem selected_ranks (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    let g := graphInput I b fit c neg
    let dim := global_dimension I b (Bridge.vertices I).length (CanonicalArena.canonical_size I)
    ∀ i : Bridge.Index I, (readRank g.order.heap g.ranks dim i).value.val=zeroRank I i := by
  dsimp only
  rw [graph_input_order,graph_input_ranks]
  exact (actual_rank_retained I b fit c neg).2.2.2.2

theorem candidate_bound (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (p : StoredPrepared I b fit c) : p.state.remaining≤1401*(N I+1)^3 := by
  rw [p.count_eq,reference_bits I (Preparation.buildCache I).value c]
  exact Arena.actual_candidate_count I (Preparation.buildCache I).value c

def extraNodeBudget (I : Instance) (b w n p : Nat) : Nat :=
  let A := N I+1
  let F := fee (parserWidth w)
  (400000000000000*A^4)*(combinedWidth I b)^2+
  p*((24*w+10035+89*(1401*A^3)+46*n+242)*F+
    32000000000000*A*(combinedWidth I b)^2)+(242*p+453)*F

theorem nodes_refine (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (rest : List (Word (globalWidth I b+1)))
    (parsed : takePackedQuery (widened_large (global_large I b)) id (x.words.toList.drop base)=some (a,rest))
    (shape : QueryShape I (widened_large (global_large I b)) id a)
    (cells : List (Cell (Bridge.vertices I).length))
    (decoded : decodeCells (widened_large (global_large I b)) (Bridge.vertices I).length a.hdr.stages.val a.cells=some cells) :
    let w := globalWidth I b+1
    let p := headerCount a.hdr
    let n := (Bridge.vertices I).length
    let backed : base+15+22*p≤x.words.size := by
      change base+15+22*headerCount a.hdr≤x.words.size
      rw [←shape_header_count I _ id a shape]
      exact pool_backed x.words base _ id a rest parsed
    let space := pool_space x trusted base p backed
    let result := fromPhysical I b fit id x base a shape backed space
    let c := TenStore.componentAt id
    let neg := TenStore.signAt id
    let d := a.hdr.stages.val
    result.value.accepted=checkDecodedNodes I c true neg d cells ∧
    result.value.visited=visitedBy (keyResult I c true neg d cells) (decodedKeys I d) ∧
    (result.value.accepted=true → result.value.visited=p) ∧
    result.bitOperations≤100000000000000000*(N I+1+w+x.words.size+1)^7+extraNodeBudget I b w n p := by
  dsimp only
  let w := globalWidth I b+1
  let F := fee (parserWidth w)
  let n := (Bridge.vertices I).length
  let p := headerCount a.hdr
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let d := a.hdr.stages.val
  let g := graphInput I b fit c neg
  let dim := global_dimension I b n (CanonicalArena.canonical_size I)
  let backed : base+15+22*p≤x.words.size := by
    change base+15+22*headerCount a.hdr≤x.words.size
    rw [←shape_header_count I _ id a shape]
    exact pool_backed x.words base _ id a rest parsed
  let space := pool_space x trusted base p backed
  let pool := copyQuery x base a.hdr backed space (widened_large (global_large I b))
  let step := selectedStep I b id a shape g.order (input_order_valid I b fit c neg)
  let cand := g.candidates
  let leaf := storedLeaf I b (parserWidth w) cand.state.heap cand.indexRef
    cand.state.ptr cand.state.remaining c true neg (candidate_ready I b fit c cand)
  let E := (89*(1401*(N I+1)^3)+46*n+242)*F+32000000000000*(N I+1)*(combinedWidth I b)^2
  obtain ⟨len,last,cost,trace,_,streamCost⟩ :=
    selected_trace I b fit id a shape (x.words.toList.drop base) rest parsed g.order
      (graph_input_order I b fit c neg) (input_order_valid I b fit c neg)
  obtain ⟨_,_,_,copyCost,_,_,_,look⟩ := validated_pool_root I _ id x trusted base a rest parsed shape cells decoded
  have ranks := selected_ranks I b fit c neg
  have scale := actual_width_mono I b
  have leg := stored_leaf_value I b (parserWidth w) cand.state.heap cand.indexRef cand.state.ptr
    cand.state.remaining c true neg (candidate_ready I b fit c cand) cand.codes cand.count_eq
  have edges (e : Code) (u v : Bridge.Index I) (count : Nat) (gain : Int) :
      (leaf e u.val v.val count gain).bitOperations≤E := by
    have h := stored_leaf_cost I b (parserWidth w) fit scale cand.state.heap cand.indexRef cand.state.ptr
      cand.state.remaining c true neg (candidate_ready I b fit c cand) cand.codes cand.count_eq e u v count gain
    have a := candidate_bound I b fit c cand
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_right F (by omega)) _)
  have order := (actual_keys_value I (parserWidth w) d).trans (keys_match I d)
  have result := body_bound I c true neg d p pool.heap pool.value space
    (widened_large (global_large I b)) g.order.heap g.ranks dim leaf step last cost _ trace len order cells
    look ranks leg scale E edges
  dsimp only at result
  unfold fromPhysical atConfiguration
  dsimp only
  simp only [cast_eq]
  rw [body_width_cast a.hdr.dimension n d _ _ shape.2.1,graph_input_count,leaf_width_exact]
  obtain ⟨value,visited,accepted,tail⟩ := result
  refine ⟨value,by rw [←order]; exact visited,accepted,?_⟩
  have scalar : ((x.words.toList.drop base).length)≤x.words.size := by simp
  have stream := Nat.le_trans streamCost
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show N I+1+w+(x.words.toList.drop base).length+1≤N I+1+w+x.words.size+1 by omega) 7))
  have shapeCost := graph_input_charge I b fit c neg
  have cCost := (prepareStored I b fit c).charge
  have width := parser_fee_mono w
  have cp := Nat.le_trans copyCost (Nat.mul_le_mul_left _ width)
  change (graphInput I b fit c neg).charge = _ at shapeCost
  rw [shapeCost]
  change pool.bitOperations+((StoredPreparation.prepare I b fit c true neg).bitOperations+
    (actualOrder I b fit c neg).bitOperations+(prepareStored I b fit c).cost+224*fee (globalWidth I b)+
    (body n d (N I) p pool.heap pool.value space (widened_large (global_large I b)) g.order.heap g.ranks dim leaf step).bitOperations+128*F)+16*F≤_
  change pool.bitOperations≤(242*p+21)*F at cp
  change (prepareStored I b fit c).cost≤_ at cCost
  change _≤100000000000000000*(N I+1+w+x.words.size+1)^7+extraNodeBudget I b w n p
  have rwBudget : (24*w+10035)*F+E=
      (24*w+10035+89*(1401*(N I+1)^3)+46*n+242)*F+
        32000000000000*(N I+1)*(combinedWidth I b)^2 := by
    dsimp only [E]
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  change (body n d (N I) p pool.heap pool.value space (widened_large (global_large I b)) g.order.heap g.ranks dim leaf step).bitOperations≤
    cost+p*((24*w+10035)*F+E)+64*F at tail
  rw [rwBudget] at tail
  change _≤100000000000000000*(N I+1+w+x.words.size+1)^7+
    ((400000000000000*(N I+1)^4)*(combinedWidth I b)^2+
    p*((24*w+10035+89*(1401*(N I+1)^3)+46*n+242)*F+
      32000000000000*(N I+1)*(combinedWidth I b)^2)+(242*p+453)*F)
  change fee (globalWidth I b)≤F at scale
  rw [show g.order=actualOrder I b fit c neg from graph_input_order I b fit c neg] at stream
  change (StoredPreparation.prepare I b fit c true neg).bitOperations+
    (actualOrder I b fit c neg).bitOperations+cost≤100000000000000000*(N I+1+w+x.words.size+1)^7 at stream
  change (prepareStored I b fit c).cost≤400000000000000*(N I+1)^4*(combinedWidth I b)^2 at cCost
  simp only [Nat.add_mul] at cp tail ⊢
  omega

end Ohlc.StoredNodes

