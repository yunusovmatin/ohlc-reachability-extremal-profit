import Continuation.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.Continuation
open Storage Bit Arena Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore

/-- The offset computation is safe even when an independently decoded
    header declares a slice that the physical array cannot supply. -/
theorem slice_operands {w : Nat} (x : External w) (safe : BoundaryOK x)
    (h : QueryHeader w) (base : Nat) (atBase : base≤x.words.size) :
    h.dimension.val<2^w ∧ h.stages.val<2^w ∧ h.stages.val+2<2^parserWidth w ∧
    h.dimension.val*h.dimension.val<2^parserWidth w ∧ headerCount h<2^parserWidth w ∧
    22*headerCount h<2^parserWidth w ∧ advance base h<2^parserWidth w ∧
    (advance base h≤x.words.size → advance base h<2^w) := by
  let n := h.dimension.val
  let d := h.stages.val
  let a := 2^w
  have nw : n<a := h.dimension.isLt
  have dw : d<a := h.stages.isLt
  have sw := safe.2.2
  rw [safe.2.1] at sw
  change x.words.size+2<a at sw
  have ap : 0<a := Nat.two_pow_pos _
  have ac : a≤a*a := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right a (show 1≤a by omega)
  have ac3 : a*a≤a*(a*a) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (a*a) (show 1≤a by omega)
  have nt := Nat.mul_le_mul (show n≤a by omega) (show n≤a by omega)
  have ds : d+2≤3*a := by omega
  have ep := Nat.mul_le_mul ds nt
  rw [Nat.mul_assoc] at ep
  have W : 2^parserWidth w=1024*(a*(a*a)) := by
    unfold parserWidth a
    rw [Nat.pow_add,show 3*w=w+(w+w) by omega,Nat.pow_add,Nat.pow_add,Nat.mul_comm _ (2^10)]
  change n<a ∧ d<a ∧ d+2<2^parserWidth w ∧ n*n<2^parserWidth w ∧
    (d+2)*(n*n)<2^parserWidth w ∧ 22*((d+2)*(n*n))<2^parserWidth w ∧
    base+15+22*((d+2)*(n*n))<2^parserWidth w ∧ (advance base h≤x.words.size → advance base h<a)
  rw [W]
  have mult := Nat.mul_le_mul_left 22 ep
  rw [←Nat.mul_assoc] at mult
  have apos : 0<a*(a*a) := Nat.mul_pos ap (Nat.mul_pos ap ap)
  exact ⟨nw,dw,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem retained_manifest (I : Instance) (b : Nat) (x : External (globalWidth I b+1))
    (v : View (globalWidth I b+1)) (ok : (checkedView I b x).value=some v) :
    ∃ d img H, (prefixRecords I b x).value=some d ∧ d.heap.allocatedWords=168 ∧
      (guardedParse x).value=some img ∧ (loadViews x v.headers 16).value=some img.queries ∧
      (loadBacked x d).retained=some H ∧ (loadBacked x d).count=10 ∧
      (loadBacked x d).historyWords=40 ∧ H.next=11 ∧ Backed x H 1 16 img.queries ∧
      (loadBacked x d).bitOperations≤(16*(globalWidth I b+1)+4700)*fee (parserWidth (globalWidth I b+1)) := by
  obtain ⟨safe,ten,fields,img,parsed,view,frame,load⟩ := checked_view_representation I b x v ok
  obtain ⟨_,d,stored,rep⟩ := (prefix_records_exact I b x).2 v ok
  have alloc := (prefix_history I b x).2.2 d stored
  obtain ⟨old,cnt,hist,H,keep,next,back⟩ :=
    load_backed_exact x d v rep safe (widened_large (global_large I b)) img.queries
      (by rw [view]; rfl) frame
  exact ⟨d,img,H,stored,alloc,parsed,old,keep,cnt,hist,next,back,(load_backed_cost x d).2.2⟩

end Ohlc.Continuation

