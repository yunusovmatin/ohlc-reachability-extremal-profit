import Ohlc.StoredEagerTotalCost
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredEager
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

/-- Actual Cache and Code reads. I and C supply erased representation proofs;
    no native Cache, typed input Code, or caller EdgeData supplies runtime values. -/
def check (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (cache : Word q)
    (C : Cache I) (cacheRep : CacheRep I H large cache C) (ptr : Word q) (c : Component) (pad : Bool) :
    Action q (EdgeData × Word q) :=
  let node:=readCodeNode H large ptr
  let context:=readContext H large cache
  let rep:=read_context_rep I H large cache C cacheRep
  let edge:=evaluateBits I H large context.value rep c pad node.value.1
  ⟨(edge.value,node.value.2),H,node.bitOperations+context.bitOperations+edge.bitOperations+32*fee q⟩

theorem check_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (cache : Word q)
    (C : Cache I) (cacheRep : CacheRep I H large cache C) (ptr : Word q) (c : Component) (pad : Bool) :
    (check I H large cache C cacheRep ptr c pad).value.1=
      (EagerBit.evaluateBits I C c pad (readCodeNode H large ptr).value.1).value ∧
    (check I H large cache C cacheRep ptr c pad).value.2=(readCodeNode H large ptr).value.2 :=
  ⟨evaluate_value I H large _ (read_context_rep I H large cache C cacheRep) C c pad _,rfl⟩

theorem check_read_only (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (cache : Word q)
    (C : Cache I) (cacheRep : CacheRep I H large cache C) (ptr : Word q) (c : Component) (pad : Bool) :
    (check I H large cache C cacheRep ptr c pad).heap=H ∧
    Extension H (check I H large cache C cacheRep ptr c pad).heap ∧
    (check I H large cache C cacheRep ptr c pad).heap.next=H.next ∧
    (check I H large cache C cacheRep ptr c pad).heap.allocatedWords=H.allocatedWords ∧
    (∀p i,(check I H large cache C cacheRep ptr c pad).heap.memory p i=H.memory p i) :=
  ⟨rfl,extension_refl H,rfl,rfl,by intros; rfl⟩

theorem check_preserves_representations (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (cache : Word q)
    (C : Cache I) (cacheRep : CacheRep I H large cache C) (ptr : Word q) (c : Component) (pad : Bool)
    (xs : List Code) (codes : CodesRep H large ptr xs) :
    CacheRep I (check I H large cache C cacheRep ptr c pad).heap large cache C ∧
    CodesRep (check I H large cache C cacheRep ptr c pad).heap large ptr xs := ⟨cacheRep,codes⟩

theorem check_cost (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (cache : Word (globalWidth I b)) (C : Cache I) (cacheRep : CacheRep I H (global_large I b) cache C)
    (ptr : Word (globalWidth I b)) (c : Component) (pad : Bool)
    (fields : CodeFields I (readCodeNode H (global_large I b) ptr).value.1) :
    (check I H (global_large I b) cache C cacheRep ptr c pad).bitOperations≤
      32000000000000*(N I+1)*(combinedWidth I b)^2 := by
  have context:=read_context_rep I H (global_large I b) cache C cacheRep
  have core:=evaluate_bits_bound I b fit H _ context c pad _ fields
  have raw : (check I H (global_large I b) cache C cacheRep ptr c pad).bitOperations≤2000000*(N I+1)*fee (globalWidth I b) := by
    dsimp only [check]; rw [read_node_cost,read_context_cost]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at core ⊢; omega
  have fees:=Nat.mul_le_mul_left (2000000*(N I+1)) (global_fee_linear I b)
  have norm : (2000000*(N I+1))*(16000000*(combinedWidth I b)^2)=32000000000000*(N I+1)*(combinedWidth I b)^2 := by
    calc
      _=(2000000*16000000)*(N I+1)*(combinedWidth I b)^2:=by ac_rfl
      _=_:=rfl
  rw [norm] at fees
  exact Nat.le_trans raw fees

theorem stored_checker_root (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (cache : Word (globalWidth I b)) (C : Cache I) (cacheRep : CacheRep I H (global_large I b) cache C)
    (ptr : Word (globalWidth I b)) (c : Component) (pad : Bool) (e : Code) (es : List Code)
    (codes : CodesRep H (global_large I b) ptr (e::es)) (generated : e∈CandidateArena.reference I c) :
    (check I H (global_large I b) cache C cacheRep ptr c pad).value.1=(EagerBit.evaluateBits I C c pad e).value ∧
    CodesRep H (global_large I b) (check I H (global_large I b) cache C cacheRep ptr c pad).value.2 es ∧
    (check I H (global_large I b) cache C cacheRep ptr c pad).heap=H ∧
    CacheRep I (check I H (global_large I b) cache C cacheRep ptr c pad).heap (global_large I b) cache C ∧
    (check I H (global_large I b) cache C cacheRep ptr c pad).heap.allocatedWords=H.allocatedWords ∧
    (check I H (global_large I b) cache C cacheRep ptr c pad).bitOperations≤32000000000000*(N I+1)*(combinedWidth I b)^2 := by
  have head:=codes_head H (global_large I b) ptr e es codes
  have fields:=measured_candidate_fields I C c e (by rw [←candidates_bits_value,←CandidateArena.reference_bits I C c]; exact generated)
  have values:=check_value I H (global_large I b) cache C cacheRep ptr c pad
  have cost:=check_cost I b fit H cache C cacheRep ptr c pad (by rw [head.1]; exact fields)
  exact ⟨by rw [values.1,head.1],by rw [values.2]; exact head.2,rfl,cacheRep,rfl,cost⟩

theorem generated_operand_widths (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (e : Code) (generated : e∈CandidateArena.reference I c) :
    (∀s∈integerCatalogue I C e,∀x∈s,intWidth x≤globalWidth I b) ∧
    (∀i∈naturalCatalogue I C e,natWidth i≤globalWidth I b) ∧
    VertexBound (N I) (2^b) (source I e) ∧ VertexBound (N I) (2^b) (target I e) := by
  have fields:=measured_candidate_fields I C c e (by rw [←candidates_bits_value,←CandidateArena.reference_bits I C c]; exact generated)
  exact ⟨fun s hs x hx=>Nat.le_trans (integer_catalogue_width I b fit C e fields s hs x hx) (word_budget_global I b).2,
    fun i hi=>Nat.le_trans (natural_catalogue_width I b C e fields i hi) (word_budget_global I b).1,
    source_bound I b fit e fields,target_bound I b fit e fields⟩

theorem arbitrary_code_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (cache : Word q)
    (C : Cache I) (cacheRep : CacheRep I H large cache C) (ptr : Word q) (c : Component) (pad : Bool)
    (e : Code) (es : List Code) (codes : CodesRep H large ptr (e::es)) :
    (check I H large cache C cacheRep ptr c pad).value.1=(EagerBit.evaluateBits I C c pad e).value ∧
    CodesRep H large (check I H large cache C cacheRep ptr c pad).value.2 es ∧
    (check I H large cache C cacheRep ptr c pad).heap=H := by
  have head:=codes_head H large ptr e es codes
  have values:=check_value I H large cache C cacheRep ptr c pad
  exact ⟨by rw [values.1,head.1],by rw [values.2]; exact head.2,rfl⟩

/-- Single invocation on the actual producer output. This is not a consuming loop. -/
def checkPrepared (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad : Bool) :
    Action (globalWidth I b) (EdgeData × Word (globalWidth I b)) :=
  let p:=prepareStored I b fit c
  let edge:=check I p.state.heap (global_large I b) p.packet.cache (buildCache I).value p.cache_rep p.state.ptr c pad
  ⟨edge.value,edge.heap,p.cost+edge.bitOperations+16*fee (globalWidth I b)⟩

theorem prepared_checker_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad : Bool) :
    let p:=prepareStored I b fit c
    (checkPrepared I b fit c pad).value.1=(EagerBit.evaluateBits I (buildCache I).value c pad
      (readCodeNode p.state.heap (global_large I b) p.state.ptr).value.1).value ∧
    (checkPrepared I b fit c pad).heap=p.state.heap ∧
    (checkPrepared I b fit c pad).bitOperations≤500000000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  let p:=prepareStored I b fit c
  have positive : 0<p.state.remaining := by
    rw [p.count_eq,CandidateArena.reference_length]
    dsimp only [totalSize]; omega
  have cost:=check_cost I b fit p.state.heap p.packet.cache _ p.cache_rep p.state.ptr c pad (cursor_read_fields p.state positive)
  have up : N I+1≤(N I+1)^4 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤4 by decide)
  have scaled:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 32000000000000 up)
  have one : 1≤(N I+1)^4:=Nat.one_le_pow _ _ (by omega)
  have overhead:=Nat.mul_le_mul_left 16 (global_fee_linear I b)
  have lift:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 256000000 one)
  have pc:=p.charge
  refine ⟨(check_value I p.state.heap (global_large I b) p.packet.cache _ p.cache_rep p.state.ptr c pad).1,rfl,?_⟩
  change p.cost+(check I p.state.heap (global_large I b) p.packet.cache _ p.cache_rep p.state.ptr c pad).bitOperations+16*fee (globalWidth I b)≤_
  simp only [Nat.mul_assoc] at cost scaled overhead lift pc ⊢; omega

theorem stored_price_head_sound {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (x : Int) (xs : List Int)
    (rep : PricesRep H large ptr (x::xs)) :
    ∃wire tail,PriceNode H large ptr wire tail ∧ finiteDecode wire=x ∧ PricesRep H large tail xs := by
  cases rep with
  | cons ptr tail wire x xs node decode rest=>exact ⟨wire,tail,node,decode,rest⟩

end StoredEager
end Ohlc
