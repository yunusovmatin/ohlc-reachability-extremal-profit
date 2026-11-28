import WitnessCertificate.Verify
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Arena Bit Witness Weighted Tropical WitnessFinish

theorem group_check_spec {w : Nat} (large : 12<2^w) (raw : Fin 10 → Weight) (ids : List (Fin 10))
    (winner : Word w) (claim : Wire w) (pass : groupCheck large raw ids winner claim=true) :
    match select raw ids with
    | none => winner.val=10 ∧ parseWeight large claim=some .infinity
    | some (id,z) => winner.val=id.val ∧
        parseWeight large claim=some (.finite (Bridge.sign (TenStore.signAt id) z)) := by
  unfold groupCheck at pass
  cases e : select raw ids with
  | none => simpa only [e,decide_eq_true_eq] using pass
  | some p =>
    rcases p with ⟨k,v⟩
    simpa only [e,decide_eq_true_eq] using pass

theorem verified_query_physical (I : Instance) (b : Nat) (fit : InputFits I b) (bs : List Bool)
    (ok : verify I b fit bs=true) (gap : GaplessFrom I.first.O I.bars)
    (id : Fin 10) :
    let large := widened_large (global_large I b)
    let c := TenStore.componentAt id
    ∃ img, parse large bs=some img ∧ ∃ h : id.val<img.queries.length,
      let a := img.queries[id.val]
      (parseRoot large (Bridge.vertices I).length a.hdr.stages.val a.hdr.terminal=some none ∧
        componentRaw I c (TenStore.signAt id)=.infinity) ∨
      ∃ r, parseRoot large (Bridge.vertices I).length a.hdr.stages.val a.hdr.terminal=some (some r) ∧
        componentRaw I c (TenStore.signAt id)=.finite r.root.gain ∧
        ∃ es completed, ∃ e : DetailedExecution I,
          Accepted I c (stripPadding es) completed (Bridge.sign (TenStore.signAt id) r.root.gain) ∧
          budget I.params c=completed+paddingCount es ∧
          schedulePeaks I.params Ohlc.initial e.ticks=walkPeaks es ∧
          e.terminal.control.completed=completed ∧ terminalControl c.terminal completed e.terminal.control ∧
          objective I.params c e.finalPrice e.terminal=Bridge.sign (TenStore.signAt id) r.root.gain := by
  obtain ⟨img,parsed,len,each,_⟩ := verify_checked I b fit bs ok
  have h : id.val<img.queries.length := by rw [len]; exact id.isLt
  let a := img.queries[id.val]
  have pass := each id h
  refine ⟨img,parsed,h,?_⟩
  rcases (query_check_sound I _ id a _ pass).2 with ⟨absent,raw⟩ | ⟨r,present,_,_⟩
  · exact Or.inl ⟨absent,(independent_score I b fit id).symm.trans raw⟩
  · exact Or.inr ⟨r,present,checked_query_physical I b fit id a pass gap r present⟩

theorem verify_rejects_tampered_query (I : Instance) (b : Nat) (fit : InputFits I b)
    (original forged : List Bool) (id : Fin 10)
    (passed : verify I b fit original=true)
    (corrupt : ∀ image altered,
      parse (widened_large (global_large I b)) original=some image →
      parse (widened_large (global_large I b)) forged=some altered →
      ∀ h₁ : id.val<image.queries.length, ∀ h₂ : id.val<altered.queries.length,
        let a := image.queries[id.val]
        let f := altered.queries[id.val]
        ∃ r : RootClaim (Bridge.vertices I).length,
          parseRoot (widened_large (global_large I b)) (Bridge.vertices I).length
            a.hdr.stages.val a.hdr.terminal=some (some r) ∧
          parseRoot (widened_large (global_large I b)) (Bridge.vertices I).length
            f.hdr.stages.val f.hdr.terminal=some (some {r with root:={r.root with gain:=r.root.gain+1}})) :
    verify I b fit forged=false := by
  cases e : verify I b fit forged
  · rfl
  · obtain ⟨image,ip,il,each,_⟩ := verify_checked I b fit original passed
    obtain ⟨altered,ap,al,other,_⟩ := verify_checked I b fit forged e
    have hi : id.val<image.queries.length := by rw [il]; exact id.isLt
    have ha : id.val<altered.queries.length := by rw [al]; exact id.isLt
    obtain ⟨r,present,tampered⟩ := corrupt image altered ip ap hi ha
    have no := query_rejects_altered_gain I _ id image.queries[id.val] altered.queries[id.val]
      (scoreAt I b fit id) r (each id hi) present tampered
    have yes := other id ha
    change queryCheck I _ id _ (scoreAt I b fit id)=true at yes
    rw [no] at yes
    cases yes

/-- The preserved terminal-cell forgery increments the gain field of the
    decoded root record exactly as in `verify_rejects_tampered_query`. -/
theorem recorded_root_forgery {n : Nat} (roots : Roots n) (i j : Fin n)
    (r : Root n) (t : Nat) (cell : roots.cells[i][j]=some r) :
    ((forgeRootGain roots i j).cells[i][j]).map (fun u => RootClaim.mk u t)=
      some ({root:={r with gain:=r.gain+1},count:=t} : RootClaim n) := by
  rw [forged_root_cell,cell]
  rfl

end Ohlc.WitnessCertificate

