import RecordStore.Lifetime
set_option autoImplicit false
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

theorem parse_at_rejects {w : Nat} (x : External w) (large : 12<2^w) (bad : ¬BoundaryOK x) :
    (parseAt x large).value=none ∧ (parseAt x large).historyWords=0 ∧
    (parseAt x large).committed=0 := by
  have e : (doubleWork (parserWidth w) w 1 0).value=2^w := by rw [double_value,Nat.one_mul]
  simp only [parseAt,boundary_at_exact x _ e,if_neg bad,and_self]

theorem malformed_record_prefix (I : Instance) (b : Nat) (x : External (globalWidth I b+1))
    (bad : ¬BoundaryOK x) :
    let r := prefixRecords I b x
    r.value=none ∧ r.historyWords=0 ∧ r.committed=0 ∧
    2*I.rest.length≤r.bitOperations := by
  dsimp only
  rw [prefix_records_eq]
  obtain ⟨v,h,c⟩ := parse_at_rejects x (widened_large (global_large I b)) bad
  have measured := width_traversal_charged I b
  exact ⟨v,h,c,by dsimp only; omega⟩

/-- Closed root for the compact parser. The retained value is the stored
    directory itself. Materialising a typed continuation is a separate action. -/
theorem stored_prefix_root (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    let r := prefixRecords I b x
    let w := globalWidth I b+1
    r.value.isSome=(checkedView I b x).value.isSome ∧
    r.bitOperations≤51000000000*(N I+w+x.words.size+2)^3 ∧
    r.historyWords≤356+240*x.words.size ∧
    r.historyWords*fee (parserWidth w)≤r.bitOperations ∧ r.committed≤10 ∧
    (¬BoundaryOK x → r.value=none ∧ r.historyWords=0 ∧ r.committed=0 ∧
      2*I.rest.length≤r.bitOperations) ∧
    ((checkedView I b x).value=none → r.value=none) ∧
    (∀ d,r.value=some d → d.heap.allocatedWords=168 ∧
      ∀ i : Fin 166,d.ptr.val<d.heap.next ∧ 2≤i.val+2 ∧
        i.val+2<d.heap.allocatedWords ∧ i.val+2<2^parserWidth w) ∧
    (∀ v,(checkedView I b x).value=some v →
      r.committed=10 ∧ ∃ d,r.value=some d ∧ DirectoryRep d v ∧
        (handoff d (2^w) rfl).value=some v ∧
        (handoff (w:=w) d (2^w) rfl).bitOperations≤3662*fee (parserWidth w) ∧
        ∃ img,(guardedParse x).value=some img ∧ (loadViews x v.headers 16).value=some img.queries) := by
  dsimp only
  obtain ⟨same,cost,hist,ten,safe,handoffRep⟩ := parser_store_root I b x
  have sizes : N I+1+(globalWidth I b+1)+x.words.size+1=
      N I+(globalWidth I b+1)+x.words.size+2 := by omega
  rw [sizes] at cost
  refine ⟨same,cost,hist,prefix_pays_allocations I b x,ten,malformed_record_prefix I b x,
    fun h=>(rejected_has_no_reference I b x h).1,safe,?_⟩
  intro v h
  obtain ⟨used,d,live,rep,read,tail⟩ := handoffRep v h
  exact ⟨used,d,live,rep,read,handoff_cost d _ rfl,tail⟩

end Ohlc.RecordStore

