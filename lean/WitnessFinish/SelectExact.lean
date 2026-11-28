import WitnessFinish.Select
set_option autoImplicit false
namespace Ohlc.WitnessFinish
open Storage Bit Tropical Witness WitnessSchedule MatrixStore WitnessConstruction WitnessIntegration

def TerminalMatch {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) (s : Witness.State n) (i j : Fin n)
    (stored : Option (Hit q)) (root : Option (Root n)) : Prop :=
  match stored,root with
  | none,none => True
  | some h,some r =>
    h.root n=some r ∧ ∃ node, s.pool.lookup r.reference=some node ∧ AtNode H large sp dim x h node ∧
      node.start=i ∧ node.finish=j ∧ node.count=h.count.val ∧
      node.gain=r.gain ∧ decodeWire h.score=.finite r.gain ∧ h.count.val=s.roots.count
  | _,_ => False

theorem select_cell_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (x : QueryHandles q) (s : Witness.State n)
    (rep : RootRep H dim x.current.root s.roots) (dir : DirRep H large sp dim x.current.dir s.pool)
    (valid : CellsValid s)
    (zp : ∀ i j : Fin n, (readPath H x.zero.paths x.zero.closure dim i j).value=
      s.pool.zero.lookup (pathKey i j)) (i j : Fin n) :
    TerminalMatch H large sp dim x s i j (selectCell H sp dim x i j).value s.roots.cells[i][j] := by
  let w := (readEncoded H x.current.root.score dim i j).value
  have rw' : decodeWire w=entries s.roots.matrix i j := read_encoded_value _ _ _ _ rep.1 _ _
  have family : rootView (x.current.root.stage.map Fin.val) i j (decodeWire w)=s.roots.cells[i][j] := by
    rw [rw']
    exact rep.2.1 i j
  cases weight : decodeWire w with
  | infinity =>
    have absent : s.roots.cells[i][j]=none := by rw [←family,weight]; rfl
    rw [absent]
    dsimp only [selectCell]
    rw [if_pos (infinite_tag w weight)]
    trivial
  | finite g =>
    let r : Root n := ⟨familyKey (x.current.root.stage.map Fin.val) i j,g⟩
    have present : s.roots.cells[i][j]=some r := by rw [←family,weight]; rfl
    obtain ⟨node,found,ni,nj,nc,ng⟩ := valid i j r present
    have gain : node.gain=g := ng
    dsimp only [selectCell]
    rw [if_neg (finite_tag w g weight),present]
    cases stage : x.current.root.stage with
    | none =>
      have looked : s.pool.lookup (.inl (pathKey i j))=some node := by
        change s.pool.lookup (familyKey (x.current.root.stage.map Fin.val) i j)=some node at found
        rw [stage] at found
        exact found
      let h : Hit q := ⟨x.zero.paths,none,cellWord dim i,cellWord dim j,w,x.current.root.count⟩
      change TerminalMatch H large sp dim x s i j (some h) (some r)
      have toRoot : h.root n=some r := by
        rw [hit_view,weight]
        change some ⟨familyKey none i j,g⟩=some r
        dsimp only [r]
        rw [stage]
        rfl
      have path : AtNode H large sp dim x h node := by
        refine ⟨i,j,rfl,rfl,rfl,?_⟩
        change ((readPath H x.zero.paths x.zero.closure dim i j).value.map (Witness.Node.mapRefs Sum.inl))=some node
        rw [zp]
        exact looked
      exact ⟨toRoot,node,found,path,ni,nj,nc.trans rep.2.2.symm,gain,weight,rep.2.2⟩
    | some k =>
      have looked : s.pool.lookup (.inr (k.val,i,j))=some node := by
        change s.pool.lookup (familyKey (x.current.root.stage.map Fin.val) i j)=some node at found
        rw [stage] at found
        exact found
      cases foundLayer : s.pool.layers[k.val]? with
      | none => simp [Pool.lookup,foundLayer] at looked
      | some L =>
        obtain ⟨ptr,f,loc,nodeRep,label,layerRep⟩ := locate_exact dir.chain k L foundLayer
        have locateVal : (locate H sp k x.current.dir.length.val x.current.dir.head).value=some ptr := by
          rw [dir.length]
          exact loc
        rw [locateVal]
        let h : Hit q := ⟨ptr,some k,cellWord dim i,cellWord dim j,w,x.current.root.count⟩
        change TerminalMatch H large sp dim x s i j (some h) (some r)
        have toRoot : h.root n=some r := by
          rw [hit_view,weight]
          change some ⟨familyKey (some k.val) i j,g⟩=some r
          dsimp only [r]
          rw [stage]
          rfl
        have path : AtNode H large sp dim x h node := by
          refine ⟨i,j,rfl,rfl,f,nodeRep,label,?_⟩
          change (readLayer H large sp ptr dim i j).value=some node
          rw [layerRep (extension_refl H)]
          simpa only [Pool.lookup,foundLayer,Option.bind_some] using looked
        exact ⟨toRoot,node,found,path,ni,nj,nc.trans rep.2.2.symm,gain,weight,rep.2.2⟩

end Ohlc.WitnessFinish
