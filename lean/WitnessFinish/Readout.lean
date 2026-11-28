import WitnessFinish.Pack
set_option autoImplicit false
namespace Ohlc.WitnessFinish
open Storage Bit Weighted Tropical Witness MatrixStore
open TenStore (get)

def readRouted {q : Nat} (H : Heap q) (sp : 22<2^q) (a : Arenas q) (dir id : Word q) :
    BitWork (Option (Choice q)) :=
  if h : id.val<10 then
    let i : Fin 10 := ⟨id.val,h⟩
    let key := readWord H dir (TenStore.dirOffset sp ⟨2*i.val,by have h:=i.isLt; omega⟩)
    let boundary := readWord H dir (TenStore.dirOffset sp ⟨2*i.val+1,by have h:=i.isLt; omega⟩)
    let v := if k : key.value.val<10 then
      let j : Fin 10 := ⟨key.value.val,k⟩
      if boundary.value=(get a j).value.handles.zero.boundary then
        (terminalAt a j).map (fun x => (j,x))
      else none
    else none
    ⟨v,key.bitOperations+boundary.bitOperations+40*fee q⟩
  else ⟨none,6*fee q⟩

def readWinner {q : Nat} (H : Heap q) (sp : 22<2^q) (a : Arenas q) (root : Word q) (g : Goal) :
    BitWork (Option (Choice q)) :=
  let f := loadPrepared H root (by omega)
  let r := readRouted H sp a f.value.vertices (g.word f.value)
  ⟨r.value,f.bitOperations+r.bitOperations+8*fee q⟩

theorem read_routed_exact {q : Nat} (H : Heap q) (sp : 22<2^q) (a : Arenas q) (dir id : Word q)
    (rep : TenStore.DirectoryRep H sp dir (boundaryRefs a)) :
    (readRouted H sp a dir id).value=followChoice a id := by
  by_cases h : id.val<10
  · let i : Fin 10 := ⟨id.val,h⟩
    have left := rep.contents ⟨2*i.val,by have hi := i.isLt; omega⟩
    have right := rep.contents ⟨2*i.val+1,by have hi := i.isLt; omega⟩
    rw [TenStore.directory_even] at left
    rw [TenStore.directory_odd, boundaryRefs,TenStore.get_map] at right
    rw [readRouted,followChoice,dif_pos h,dif_pos h]
    dsimp only [readWord]
    change (if k : (H.memory dir _).val<10 then _ else none)=_
    rw [left]
    have small : (TenStore.idWord sp i).val<10 := i.isLt
    rw [dif_pos small]
    change (if H.memory dir _=(get a i).value.handles.zero.boundary then _ else none)=_
    rw [right,if_pos rfl]
    rfl
  · rw [readRouted,followChoice,dif_neg h,dif_neg h]

theorem read_winner_exact {q : Nat} (H : Heap q) (sp : 22<2^q) (a : Arenas q) (root dir score : Word q)
    (g : Goal) (node : StoredPreparation.Node H root (by omega) (outputFields (by omega) dir score (plan a).value))
    (rep : TenStore.DirectoryRep H sp dir (boundaryRefs a)) :
    (readWinner H sp a root g).value=(selectHits (terminalAt a) g.ids).value := by
  dsimp only [readWinner]
  rw [load_prepared_exact H root _ _ node]
  change (readRouted H sp a dir _).value=_
  rw [read_routed_exact _ _ _ _ _ rep]
  cases g <;> exact follow_choice_exact (by omega) a _

theorem read_winner_cost {q : Nat} (H : Heap q) (sp : 22<2^q) (a : Arenas q) (root : Word q) (g : Goal) :
    (readWinner H sp a root g).bitOperations≤94*fee q := by
  dsimp only [readWinner]
  rw [load_prepared_cost]
  unfold readRouted
  split <;> simp only [readWord] <;> omega

end Ohlc.WitnessFinish
