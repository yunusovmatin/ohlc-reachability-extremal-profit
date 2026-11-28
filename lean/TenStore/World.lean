import TenStore.Bounds
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore PowerStore

structure ArenaAddress (q : Nat) where
 arena : Fin 11
 cell : Address q
 deriving DecidableEq

def encodeArenaAddress {q : Nat} (a : ArenaAddress q) : Nat×Nat×Nat:=
 (a.arena.val,(encodeAddress a.cell).1,(encodeAddress a.cell).2)

def decodeArenaAddress (q : Nat) (id segment offset : Nat) : Option (ArenaAddress q):=
 if h : id<11 then (decodeAddress q segment offset).map (fun cell=>⟨⟨id,h⟩,cell⟩) else none

theorem arena_address_roundtrip {q : Nat} (a : ArenaAddress q) :
 decodeArenaAddress q (encodeArenaAddress a).1 (encodeArenaAddress a).2.1 (encodeArenaAddress a).2.2=some a := by
 cases a with
 | mk id cell=>
  simp only [encodeArenaAddress,decodeArenaAddress,dif_pos id.isLt,decode_encode_address,Option.map_some]

theorem arena_id_width (i : Fin 11) : natWidth i.val≤4:=
 nat_width_of_magnitude _ _ (by decide) (by have h:=i.isLt;change i.val<16;omega)

theorem arena_address_width (I : Instance) (b : Nat) (a : ArenaAddress (globalWidth I b)) :
 natWidth (encodeArenaAddress a).1+natWidth (encodeArenaAddress a).2.1+natWidth (encodeArenaAddress a).2.2≤164*combinedWidth I b := by
 have id:=arena_id_width a.arena
 have cell:=address_width (global_width_positive I b) a.cell
 have width:=global_width_linear I b
 have positive : 1≤combinedWidth I b:=by have h:=count_log_positive I;dsimp only [combinedWidth];omega
 dsimp only [encodeArenaAddress]
 omega

def arenaAt {q : Nat} (out : Evaluation q) (id : Fin 11) : Heap q:=
 if h : id.val<10 then get out.queries.heaps ⟨id.val,h⟩ else out.output

def sourceArena (i : Fin 10) : Fin 11:=⟨i.val,by have h:=i.isLt;omega⟩
def outputArena : Fin 11:=⟨10,by decide⟩

theorem arena_at_source {q : Nat} (out : Evaluation q) (i : Fin 10) :
 arenaAt out (sourceArena i)=get out.queries.heaps i := by
 dsimp only [arenaAt,sourceArena]
 rw [dif_pos i.isLt]

theorem arena_at_output {q : Nat} (out : Evaluation q) : arenaAt out outputArena=out.output := by
 rw [arenaAt,dif_neg (by decide : ¬outputArena.val<10)]

theorem output_finite (I : Instance) (b : Nat) (fit : InputFits I b) :
 (evaluate I b fit).output.next<2^(globalWidth I b) ∧ (evaluate I b fit).output.allocatedWords<2^(globalWidth I b) := by
 have lower:=Nat.pow_le_pow_right (by decide : 0<2) (show 6≤globalWidth I b by dsimp only [globalWidth];omega)
 change 64≤2^(globalWidth I b) at lower
 rw [output_next,output_words];omega

theorem all_arenas_finite (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 11) :
 (arenaAt (evaluate I b fit) id).next<2^(globalWidth I b) ∧
 (arenaAt (evaluate I b fit) id).allocatedWords<2^(globalWidth I b) := by
 by_cases h : id.val<10
 · rw [arenaAt,dif_pos h]
   have bound:=per_arena_bounds I b fit ⟨id.val,h⟩
   exact ⟨bound.2.1,bound.2.2.2⟩
 · rw [arenaAt,dif_neg h]
   exact output_finite I b fit

theorem output_scalar_widths (I : Instance) (b : Nat) (fit : InputFits I b) :
 wordWidth (evaluate I b fit).value.markedLo≤globalWidth I b+3 ∧
 wordWidth (evaluate I b fit).value.markedHi≤globalWidth I b+3 ∧
 wordWidth (evaluate I b fit).value.quotaLo≤globalWidth I b+3 ∧
 wordWidth (evaluate I b fit).value.quotaHi≤globalWidth I b+3 := by
 have rep:=evaluate_rep I b fit
 rw [←evaluate_value I b fit] at rep
 obtain ⟨p,node,eq⟩:=rep
 rw [←eq]
 exact ⟨wire_width (global_width_positive I b) p.markedLo,wire_width (global_width_positive I b) p.markedHi,
  wire_width (global_width_positive I b) p.quotaLo,wire_width (global_width_positive I b) p.quotaHi⟩

theorem directory_rep_extension {q : Nat} {H J : Heap q} (ext : Extension H J) (space : 22<2^q)
 (ref : Word q) (refs : Ten (Word q)) (rep : DirectoryRep H space ref refs) : DirectoryRep J space ref refs :=
 ⟨Nat.lt_of_lt_of_le rep.live ext.next,(congrArg Fin.val (ext.frame ref rep.live _)).trans rep.tag,
  (congrArg Fin.val (ext.frame ref rep.live _)).trans rep.length,fun i=>(ext.frame ref rep.live _).trans (rep.contents i)⟩

theorem final_directory_rep (I : Instance) (b : Nat) (fit : InputFits I b) :
 DirectoryRep (evaluate I b fit).output (directorySpace I b) (evaluate I b fit).directory (evaluate I b fit).queries.refs := by
 let qs:=runTen I b fit
 let d:=storeDirectory (emptyHeap (globalWidth I b)) (directorySpace I b) qs.refs (initialRoom I b)
 let valid : ValidDirectory d.heap (directorySpace I b) d.value:=⟨qs.refs,directory_rep _ _ _ _⟩
 have rep:=directory_rep (emptyHeap (globalWidth I b)) (directorySpace I b) qs.refs (initialRoom I b)
 have ext:=assemble_extension qs.heaps d.heap (global_large I b) (directorySpace I b) d.value valid (loadedSafe I b fit) (outputRoom I b qs.refs)
 have out:=directory_rep_extension ext (directorySpace I b) d.value qs.refs rep
 rw [evaluate.eq_def]
 exact out
end Ohlc.TenStore
