import StoredPreparation

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace MatrixStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena StoredPreparation

def loadField {q : Nat} (H : Heap q) (ref : Word q) (space : 14<2^q) (i : Fin 12) : BitWork (Word q) :=
  readWord H ref (StoredPreparation.offset space i)

/-- Twelve actual binary-store reads. Fixed-size scratch construction/control
    is charged; no native matrix or rank vector is returned. -/
def loadPrepared {q : Nat} (H : Heap q) (ref : Word q) (space : 14<2^q) : BitWork (Fields q) :=
  let a:=loadField H ref space 0
  let b:=loadField H ref space 1
  let c:=loadField H ref space 2
  let d:=loadField H ref space 3
  let e:=loadField H ref space 4
  let f:=loadField H ref space 5
  let g:=loadField H ref space 6
  let h:=loadField H ref space 7
  let i:=loadField H ref space 8
  let j:=loadField H ref space 9
  let k:=loadField H ref space 10
  let l:=loadField H ref space 11
  ⟨⟨a.value,b.value,c.value,d.value,e.value,f.value,g.value,h.value,i.value,j.value,k.value,l.value⟩,
    a.bitOperations+b.bitOperations+c.bitOperations+d.bitOperations+e.bitOperations+f.bitOperations+
    g.bitOperations+h.bitOperations+i.bitOperations+j.bitOperations+k.bitOperations+l.bitOperations+32*fee q⟩

theorem load_prepared_exact {q : Nat} (H : Heap q) (ref : Word q) (space : 14<2^q) (f : Fields q)
    (rep : StoredPreparation.Node H ref space f) : (loadPrepared H ref space).value=f := by
  have a:=rep.contents 0;have b:=rep.contents 1;have c:=rep.contents 2
  have d:=rep.contents 3;have e:=rep.contents 4;have f0:=rep.contents 5
  have g:=rep.contents 6;have h:=rep.contents 7;have i:=rep.contents 8
  have j:=rep.contents 9;have k:=rep.contents 10;have l:=rep.contents 11
  dsimp only [loadPrepared,loadField,readWord]
  rw [a,b,c,d,e,f0,g,h,i,j,k,l]
  rfl

theorem load_prepared_cost {q : Nat} (H : Heap q) (ref : Word q) (space : 14<2^q) :
    (loadPrepared H ref space).bitOperations=44*fee q := by
  dsimp only [loadPrepared,loadField,readWord];omega

theorem shared_width (I : Instance) (b : Nat) : NumericalBit.width I b=globalWidth I b:=rfl

/-- Exact actual A1 interface. Native p is specification-only in this proposition. -/
theorem actual_prepared_reads (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    let out:=StoredPreparation.prepare I b fit c true neg
    let p:=(queryPreparation I (buildCache I).value c true neg).value
    let f:=(loadPrepared out.heap out.value (record_space I b)).value
    f.count.val=p.vertices.length ∧
    PairRep out.heap ⟨f.zero,f.one⟩ (queryDimension I b c p) p.matrices ∧
    RankRep out.heap f.labels p.labels.toList (queryRankSpace I b c p) 4 ∧
    f.start.val=p.start.val ∧ f.finish.val=p.finish.val ∧
    (loadPrepared out.heap out.value (record_space I b)).bitOperations=44*fee (globalWidth I b) := by
  obtain ⟨f,rep,vs,count,mat,labels,start,finish,rest⟩:=prepare_rep I b fit c true neg
  dsimp only
  rw [load_prepared_exact _ _ _ f rep]
  exact ⟨count,mat,labels,start,finish,load_prepared_cost _ _ _⟩

end MatrixStore
end Ohlc
