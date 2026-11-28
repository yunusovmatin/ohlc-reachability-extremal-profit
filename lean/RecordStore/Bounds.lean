import RecordStore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

theorem header_operands {w : Nat} (x : External w) (valid : BoundaryOK x) (base : Nat)
    (room : base+15≤x.words.size) :
    let b := (bankOf x.words 15 base room (by decide)).value
    let n := (field b 4).value
    let d := (field b 5).value
    let p := (d+2)*(n*n)
    n<2^w ∧ d<2^w ∧ d+2<2^parserWidth w ∧ n*n<2^parserWidth w ∧ p<2^parserWidth w ∧
    22*p<2^parserWidth w ∧ base+15+22*p<2^parserWidth w ∧
    (base+15+22*p≤x.words.size → base+15+22*p<2^w) := by
  dsimp only
  let b := (bankOf x.words 15 base room (by decide)).value
  let n := (field b 4).value
  let d := (field b 5).value
  let p := (d+2)*(n*n)
  let a := 2^w
  have nw : n<a := (read_register_width x.words base room (by decide) 4).1
  have dw : d<a := (read_register_width x.words base room (by decide) 5).1
  have size := valid.2.2
  rw [valid.2.1] at size
  change x.words.size+2<a at size
  have ap : 0<a := Nat.two_pow_pos _
  have ac : a≤a*a := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right a (show 1≤a by omega)
  have ac3 : a*a≤a*(a*a) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (a*a) (show 1≤a by omega)
  have nt := Nat.mul_le_mul (show n≤a by omega) (show n≤a by omega)
  have ds : d+2≤3*a := by omega
  have ep := Nat.mul_le_mul ds nt
  change p≤3*a*(a*a) at ep
  rw [Nat.mul_assoc] at ep
  have W : 2^parserWidth w=1024*(a*(a*a)) := by
    unfold parserWidth a
    rw [Nat.pow_add,show 3*w=w+(w+w) by omega,Nat.pow_add,Nat.pow_add,Nat.mul_comm _ (2^10)]
  change n<a ∧ d<a ∧ d+2<2^parserWidth w ∧ n*n<2^parserWidth w ∧ p<2^parserWidth w ∧
    22*p<2^parserWidth w ∧ base+15+22*p<2^parserWidth w ∧ (base+15+22*p≤x.words.size → base+15+22*p<a)
  rw [W]
  have rr : base+15≤x.words.size := room
  have mult := Nat.mul_le_mul_left 22 ep
  rw [←Nat.mul_assoc] at mult
  have apos : 0<a*(a*a) := Nat.mul_pos ap (Nat.mul_pos ap ap)
  exact ⟨nw,dw,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem retained_directory_read {q : Nat} (d : Bank q 166) (live : d.heap.allocatedWords=168)
    (i : Fin 166) : d.ptr.val<d.heap.next ∧ 2≤i.val+2 ∧ i.val+2<d.heap.allocatedWords ∧
      i.val+2<2^q := by
  obtain ⟨p,o,_,a⟩ := raw_address d i
  have h := i.isLt
  exact ⟨p,o,by omega,a⟩

theorem rejected_has_no_reference (I : Instance) (b : Nat)
    (x : External (globalWidth I b+1)) (rejected : (checkedView I b x).value=none) :
    (prefixRecords I b x).value=none ∧ (prefixRecords I b x).historyWords≤356+240*x.words.size := by
  have bnd := (prefix_records_exact I b x).1
  rw [rejected] at bnd
  have result : (prefixRecords I b x).value=none := by
    cases h : (prefixRecords I b x).value with
    | none => rfl
    | some d => rw [h] at bnd; cases bnd
  exact ⟨result,(prefix_history I b x).1⟩

theorem prefix_retained_handoff (I : Instance) (b : Nat) (x : External (globalWidth I b+1))
    (v : View (globalWidth I b+1)) (pass : (checkedView I b x).value=some v) :
    ∃ dir, (prefixRecords I b x).value=some dir ∧
      (handoff dir (2^(globalWidth I b+1)) rfl).value=some v ∧
      ∃ img, (guardedParse x).value=some img ∧
        (loadViews x v.headers 16).value=some img.queries := by
  obtain ⟨_,dir,stored,rep⟩ := (prefix_records_exact I b x).2 v pass
  obtain ⟨_,ten,_,img,parsed,_,_,views⟩ := checked_view_representation I b x v pass
  exact ⟨dir,stored,handoff_exact dir _ rfl v rep ten,img,parsed,views⟩

theorem parser_store_root (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    let r := prefixRecords I b x
    r.value.isSome=(checkedView I b x).value.isSome ∧
    r.bitOperations≤51000000000*(N I+1+(globalWidth I b+1)+x.words.size+1)^3 ∧
    r.historyWords≤356+240*x.words.size ∧ r.committed≤10 ∧
    (∀ d,r.value=some d → d.heap.allocatedWords=168 ∧
      ∀ i : Fin 166,d.ptr.val<d.heap.next ∧ 2≤i.val+2 ∧
        i.val+2<d.heap.allocatedWords ∧ i.val+2<2^parserWidth (globalWidth I b+1)) ∧
    (∀ v,(checkedView I b x).value=some v →
      r.committed=10 ∧ ∃ d,r.value=some d ∧ DirectoryRep d v ∧
        (handoff d (2^(globalWidth I b+1)) rfl).value=some v ∧
        ∃ img,(guardedParse x).value=some img ∧ (loadViews x v.headers 16).value=some img.queries) := by
  dsimp only
  obtain ⟨same,passed⟩ := prefix_records_exact I b x
  obtain ⟨hist,ten,allocated⟩ := prefix_history I b x
  refine ⟨same,prefix_records_bound I b x,hist,ten,?_,?_⟩
  · intro d live
    exact ⟨allocated d live,retained_directory_read d (allocated d live)⟩
  · intro v p
    obtain ⟨used,d,ok,rep⟩ := passed v p
    obtain ⟨d',ok',read,tail⟩ := prefix_retained_handoff I b x v p
    rw [ok] at ok'
    cases ok'
    exact ⟨used,d,ok,rep,read,tail⟩

end Ohlc.RecordStore


