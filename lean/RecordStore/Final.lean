import RecordStore.Representation
set_option autoImplicit false
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

/-- Original-input interface for the stored parser and the charged readout
    expected by the existing continuation. The directory is the only retained
    parser allocation. The history includes all scratch allocations. -/
theorem complete_record_prefix (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    let r := prefixRecords I b x
    let w := globalWidth I b+1
    r.value.isSome=(checkedView I b x).value.isSome ∧
    r.bitOperations≤51000000000*(N I+w+x.words.size+2)^3 ∧
    r.historyWords≤356+240*x.words.size ∧ r.historyWords<2^parserWidth w ∧
    r.historyWords*fee (parserWidth w)≤r.bitOperations ∧ r.committed≤10 ∧
    (¬BoundaryOK x → r.value=none ∧ r.historyWords=0 ∧ r.committed=0 ∧
      2*I.rest.length≤r.bitOperations) ∧
    ((checkedView I b x).value=none → r.value=none) ∧
    (∀ d,r.value=some d → d.heap.allocatedWords=168 ∧
      ∀ i : Fin 166,d.ptr.val<d.heap.next ∧ 2≤i.val+2 ∧
        i.val+2<d.heap.allocatedWords ∧ i.val+2<2^parserWidth w) ∧
    (BoundaryOK x → ∀ base (room : base+15≤x.words.size),
      let bank := (bankOf x.words 15 base room (by decide)).value
      let n := (field bank 4).value
      let stages := (field bank 5).value
      let count := (stages+2)*(n*n)
      n<2^w ∧ stages<2^w ∧ stages+2<2^parserWidth w ∧
      n*n<2^parserWidth w ∧ count<2^parserWidth w ∧ 22*count<2^parserWidth w ∧
      base+15+22*count<2^parserWidth w ∧
      (base+15+22*count≤x.words.size → base+15+22*count<2^w)) ∧
    (∀ k base (room : base+k≤x.words.size) (small : k≤22) (i : Fin k),
      let f := (field (bankOf x.words k base room small).value i).value
      natWidth f≤parserWidth w ∧ natWidth (f+1)≤parserWidth w ∧
      school (natWidth (f+1)) (natWidth (2^w))≤fee (parserWidth w)) ∧
    (∀ v,(checkedView I b x).value=some v →
      r.committed=10 ∧ (viewFields v).length=166 ∧
      ∃ d,r.value=some d ∧ DirectoryRep d v ∧
        (handoffWithCap d).value=some v ∧
        (handoffWithCap (w:=w) d).bitOperations≤(8*w+3686)*fee (parserWidth w) ∧
        ∃ img,(guardedParse x).value=some img ∧ (loadViews x v.headers 16).value=some img.queries) := by
  dsimp only
  obtain ⟨same,cost,hist,paid,ten,preflight,no,safe,pass⟩ := stored_prefix_root I b x
  have space : (prefixRecords I b x).historyWords<2^parserWidth (globalWidth I b+1) := by
    rw [prefix_records_eq]
    exact history_capacity x (widened_large (global_large I b))
  refine ⟨same,cost,hist,space,paid,ten,preflight,no,safe,header_operands x,(fun _ base room small i=>wire_register_primitives x.words base room small i),?_⟩
  intro v yes
  obtain ⟨used,d,live,rep,_,_,tail⟩ := pass v yes
  obtain ⟨_,len,layout,_⟩ := checked_view_representation I b x v yes
  exact ⟨used,layout,d,live,rep,handoff_with_cap_exact d v rep len,handoff_with_cap_cost d,tail⟩

end Ohlc.RecordStore



