import StoredNodes.Lookup
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys NodePass

def headerCount {w : Nat} (h : QueryHeader w) : Nat := extent h.dimension.val h.stages.val

theorem shape_header_count {w : Nat} (I : Instance) (large : 12<2^w) (id : Fin 10)
    (a : QueryImage w) (shape : QueryShape I large id a) :
    a.cells.length=headerCount a.hdr := shape.2.2.2

/-- The physical buffer determines the available memory. The stage and
    dimension fields determine how much of the already validated slice to copy. -/
def copyQuery {w : Nat} (x : External w) (base : Nat) (h : QueryHeader w)
    (backed : base+15+22*headerCount h≤x.words.size) (space : 22*headerCount h+2<2^w)
    (large : 12<2^w) : Action w (Word w) :=
  let out := copyPool x.words base (headerCount h) backed space (by omega)
  ⟨out.value,out.heap,out.bitOperations+16*fee w⟩

theorem copy_query_rep {w : Nat} (I : Instance) (large : 12<2^w) (id : Fin 10)
    (x : External w) (base : Nat) (a : QueryImage w) (rest : List (Word w))
    (parsed : takePackedQuery large id (x.words.toList.drop base)=some (a,rest))
    (shape : QueryShape I large id a)
    (backed : base+15+22*headerCount a.hdr≤x.words.size) (space : 22*headerCount a.hdr+2<2^w) :
    let out := copyQuery x base a.hdr backed space large
    WirePool out.heap out.value (headerCount a.hdr) space (a.cells.flatMap slotFields) ∧
    out.heap.next=2 ∧ out.heap.allocatedWords=22*headerCount a.hdr+2 ∧
    out.bitOperations≤(242*headerCount a.hdr+21)*fee w := by
  dsimp only
  have eq := shape_header_count I large id a shape
  suffices helper : ∀ p (e : a.cells.length=p) (h : base+15+22*p≤x.words.size) (space : 22*p+2<2^w),
    let out := copyPool x.words base p h space (by omega)
    WirePool out.heap out.value p space (a.cells.flatMap slotFields) ∧
      out.heap.next=2 ∧ out.heap.allocatedWords=22*p+2 ∧ out.bitOperations≤(242*p+5)*fee w by
    obtain ⟨repr,addr,size,cost⟩ := helper _ eq backed space
    refine ⟨repr,addr,size,?_⟩
    change (copyPool x.words base (headerCount a.hdr) backed space _).bitOperations+16*fee w≤_
    simp only [Nat.add_mul] at cost ⊢
    omega
  intro p e h space
  subst p
  exact pool_copy_value x.words base large id a rest parsed h space

theorem validated_pool_root {w : Nat} (I : Instance) (large : 12<2^w) (id : Fin 10)
    (x : External w) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage w) (rest : List (Word w))
    (parsed : takePackedQuery large id (x.words.toList.drop base)=some (a,rest))
    (shape : QueryShape I large id a) (cells : List (Cell (Bridge.vertices I).length))
    (decoded : decodeCells large (Bridge.vertices I).length a.hdr.stages.val a.cells=some cells) :
    let p := headerCount a.hdr
    let backed : base+15+22*p≤x.words.size :=
      by change base+15+22*headerCount a.hdr≤x.words.size
         rw [←shape_header_count I large id a shape]
         exact pool_backed x.words base large id a rest parsed
    let space := pool_space x trusted base p backed
    let out := copyQuery x base a.hdr backed space large
    WirePool out.heap out.value p space (a.cells.flatMap slotFields) ∧
    out.heap.next=2 ∧ out.heap.allocatedWords=22*p+2 ∧ out.bitOperations≤(242*p+21)*fee w ∧
    cells.length=p ∧ (∀ v, some v∈cells → NodeFits w v ∧ InstructionStages a.hdr.stages.val v.instruction) ∧
    (∀ i, (loadCell out.heap out.value space large (Bridge.vertices I).length a.hdr.stages.val i).value=cells[i]?) ∧
    (∀ k : Ref (Bridge.vertices I).length,
      (poolLookup out.heap out.value space large a.hdr.stages.val k).value=
        decodedLookup a.hdr.stages.val cells k) := by
  dsimp only
  let p := headerCount a.hdr
  have len : a.cells.length=p := shape_header_count I large id a shape
  let backed : base+15+22*p≤x.words.size := by rw [←len]; exact pool_backed x.words base large id a rest parsed
  let space := pool_space x trusted base p backed
  let out := copyQuery x base a.hdr backed space large
  obtain ⟨rep,addr,size,work⟩ := copy_query_rep I large id x base a rest parsed shape backed space
  obtain ⟨sizeDecoded,fields⟩ := decoded_pool_fields large a.cells cells decoded
  exact ⟨rep,addr,size,work,sizeDecoded.trans len,fields,
    fun i => load_cell_exact out.heap out.value space large a.cells len rep cells decoded i,
    fun k => pool_lookup_exact out.heap out.value space large a.cells len rep cells decoded k⟩

end Ohlc.StoredNodes

