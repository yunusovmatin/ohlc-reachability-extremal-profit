import WitnessFinish.Ready
set_option autoImplicit false
set_option maxRecDepth 8192
set_option cleanup.letToHave false
namespace Ohlc.WitnessFinish
open Storage Bit Weighted Tropical Total Witness WitnessSchedule MatrixStore WitnessConstruction WitnessIntegration Arena
attribute [local irreducible] ProvenancePass.complete executeZero WitnessIntegration.sourceOf loadPrepared runBudget

/-- Read and use the stored dimension. The equation certifies the count but is erased. -/
def selectLoaded {q n : Nat} (m : Nat) (eq : m=n) (H : Heap q) (sp : 14<2^q)
    (dim : Dimension q n) (x : QueryHandles q) : BitWork (Option (Hit q)) := by
  subst n
  exact selectTerminal H sp dim x

theorem loaded_eq {q n : Nat} (m : Nat) (eq : m=n) (H : Heap q) (sp : 14<2^q)
    (dim : Dimension q n) (x : QueryHandles q) :
    selectLoaded m eq H sp dim x=selectTerminal H sp dim x := by subst n; rfl

def liftSelect {q n : Nat} (H : Heap q) (sp : 14<2^q) (dim : Dimension q n) (x : QueryHandles q)
    (eq : (loadPrepared H x.zero.boundary sp).value.count.val=n) : BitWork (Option (Hit q)) :=
  let hdr := loadPrepared H x.zero.boundary sp
  let out := selectLoaded hdr.value.count.val eq H sp dim x
  ⟨out.value,hdr.bitOperations+out.bitOperations+8*fee q⟩

theorem lift_select_cost {q n : Nat} (H : Heap q) (sp : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) (eq : (loadPrepared H x.zero.boundary sp).value.count.val=n) :
    (liftSelect H sp dim x eq).bitOperations≤(56*x.current.dir.length.val+150)*fee q := by
  have h := select_terminal_cost H sp dim x
  dsimp only [liftSelect]
  rw [loaded_eq,load_prepared_cost,Nat.add_mul]
  rw [Nat.add_mul] at h
  omega

structure Selected {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) (d : Source n) (t : Nat) (hit : Option (Hit q)) : Prop where
  exactRoot : hit.bind (Hit.root n)=(runCore d t).terminal
  live : ∀ h, hit=some h → ∃ (i j : Fin n) (r : Root n) (node : Witness.Node n (Ref n)),
    d.start=some i ∧ d.finish=some j ∧ h.root n=some r ∧
    (core d t).pool.lookup r.reference=some node ∧ AtNode H large sp dim x h node ∧
    h.address.val<H.next ∧ node.start=i ∧ node.finish=j ∧ node.count=h.count.val ∧
    h.count.val=t ∧ node.gain=r.gain ∧ decodeWire h.score=.finite r.gain

theorem node_live {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) (h : Hit q) (node : Witness.Node n (Ref n))
    (zero : x.zero.paths.val<H.next) (atNode : AtNode H large sp dim x h node) : h.address.val<H.next := by
  obtain ⟨i,j,_,_,p⟩ := atNode
  cases hs : h.stage with
  | none =>
    rw [hs] at p
    exact p.1 ▸ zero
  | some k =>
    rw [hs] at p
    obtain ⟨f,node,_,_⟩ := p
    exact node.live

theorem lift_select_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) (d : Source n) (t : Nat) (ready : Ready H sp dim x d t)
    (rep : RootRep H dim x.current.root (core d t).roots)
    (dir : DirRep H large sp dim x.current.dir (core d t).pool)
    (valid : CellsValid (core d t)) :
    Selected H large sp dim x d t (liftSelect H sp dim x ready.count).value := by
  dsimp only [liftSelect]
  rw [loaded_eq]
  dsimp only [selectTerminal]
  rw [ready.endpoints]
  cases ds : d.start <;> cases df : d.finish
  case none.none => exact ⟨by simp [runCore,ds,df], by simp⟩
  case none.some => exact ⟨by simp [runCore,ds,df], by simp⟩
  case some.none => exact ⟨by simp [runCore,ds,df], by simp⟩
  rename_i i j
  have cell := select_cell_exact H large sp dim x (core d t) rep dir valid ready.path i j
  cases h : (selectCell H sp dim x i j).value with
  | none =>
    rw [h] at cell
    cases root : (core d t).roots.cells[i][j] with
    | none => exact ⟨by simpa [runCore,ds,df] using root.symm,by simp⟩
    | some r => rw [root] at cell; exact False.elim cell
  | some hit =>
    rw [h] at cell
    cases root : (core d t).roots.cells[i][j] with
    | none => rw [root] at cell; exact False.elim cell
    | some r =>
      rw [root] at cell
      obtain ⟨decode,node,lookup,path,ni,nj,nc,gain,score,hCount⟩ := cell
      refine ⟨?_,?_⟩
      · simpa [runCore,ds,df,decode] using root.symm
      · intro h eq
        have eh : hit=h := Option.some.inj eq
        subst h
        refine ⟨i,j,r,node,ds,df,decode,lookup,path,node_live H large sp dim x hit node ready.pathLive path,ni,nj,nc,hCount.trans (core_count d t),gain,score⟩

end Ohlc.WitnessFinish
