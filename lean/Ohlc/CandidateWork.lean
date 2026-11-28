import Ohlc.GeneratorWork

set_option autoImplicit false
namespace Ohlc
namespace Arithmetic
open Preparation Weighted Tropical

/-- Used only at syntactically fixed finite literal lists below: cells and fixed records. -/
def literal {α : Type} (xs : List α) : Work (List α) := ⟨xs,2*xs.length+1⟩
theorem literal_value {α : Type} (xs : List α) : (literal xs).value=xs := rfl
theorem literal_charge {α : Type} (xs : List α) : (literal xs).charge=2*xs.length+1 := rfl
def consWork {α : Type} (x : α) (tail : Work (List α)) : Work (List α) :=
  ⟨x::tail.value,tail.charge+3⟩

def liveWork (I : Instance) (C : Cache I) : Work (List Live) :=
  consWork .waiting (mapWork (fun h => ⟨Live.active h,1⟩) C.critical)
def sourceInner (I : Instance) (C : Cache I) (i : Nat) (l : Live) : Work (List Code) :=
  consWork (.noStop i l) (flatWork (fun f => literal [Code.firstLoss i l f,.firstDisable i l f]) C.critical)
def sourceWork (I : Instance) (C : Cache I) (i : Nat) : Work (List Code) :=
  let ls := liveWork I C
  let result := flatWork (sourceInner I C i) ls.value
  ⟨result.value,ls.charge+result.charge+3⟩
def repeatWork (I : Instance) (C : Cache I) (i : Nat) : Work (List Code) :=
  flatWork (fun f => literal [Code.repeatLoss i false f,.repeatLoss i true f,
    .repeatDisable i false f,.repeatDisable i true f,.finishActive i false f,.finishActive i true f]) C.critical
def candleWork (I : Instance) (C : Cache I) (i : Nat) : Work (List Code) :=
  let s := sourceWork I C i
  let r := repeatWork I C i
  let f := literal [Code.finishWaiting i]
  let rf := appendWork r.value f.value
  let all := appendWork s.value rf.value
  ⟨all.value,s.charge+r.charge+f.charge+rf.charge+all.charge+8⟩
def candidatesWork (I : Instance) (C : Cache I) (c : Component) : Work (List Code) :=
  let indices := rangeWork C.size
  let candles := flatWork (candleWork I C) indices.value
  let ls := liveWork I C
  let marks := mapWork (fun l => ⟨Code.marking l,1⟩) ls.value
  let pad := if mayPad c then literal [Code.padding c.terminal] else literal []
  let first := appendWork candles.value marks.value
  let all := appendWork first.value pad.value
  ⟨all.value,indices.charge+candles.charge+ls.charge+marks.charge+pad.charge+first.charge+all.charge+10⟩
def vertexWork (I : Instance) (C : Cache I) : Work (List Vertex) :=
  let ls := liveWork I C
  let before := rangeWork (C.size+1)
  let during := rangeWork C.size
  let boundary := flatWork (fun i => mapWork (fun l => ⟨Vertex.boundary i l,1⟩) ls.value) before.value
  let post := flatWork (fun i => literal [Vertex.postLoss i false,.postLoss i true]) during.value
  let ends := literal [Vertex.terminal .live,.terminal .nonloss,.terminal .loss]
  let last := appendWork post.value ends.value
  let all := appendWork boundary.value last.value
  ⟨all.value,ls.charge+before.charge+during.charge+boundary.charge+post.charge+ends.charge+last.charge+all.charge+10⟩

theorem live_work_value (I : Instance) (C : Cache I) : (liveWork I C).value=Preparation.liveOptions I C := by
  simp only [liveWork,consWork,map_value,Preparation.liveOptions]
theorem source_inner_value (I : Instance) (C : Cache I) (i : Nat) (l : Live) :
    (sourceInner I C i l).value=.noStop i l :: C.critical.flatMap (fun f => [.firstLoss i l f,.firstDisable i l f]) := by
  simp only [sourceInner,consWork,flat_value,literal]
theorem source_work_value (I : Instance) (C : Cache I) (i : Nat) :
    (sourceWork I C i).value=Preparation.sourceChoices I C i := by
  simp only [sourceWork,flat_value,live_work_value,source_inner_value,Preparation.sourceChoices]
theorem repeat_work_value (I : Instance) (C : Cache I) (i : Nat) :
    (repeatWork I C i).value=Preparation.repeatChoices I C i := by
  simp only [repeatWork,flat_value,literal,Preparation.repeatChoices]
theorem candle_work_value (I : Instance) (C : Cache I) (i : Nat) :
    (candleWork I C i).value=Preparation.candleChoices I C i := by
  simp only [candleWork,append_value,source_work_value,repeat_work_value,literal,Preparation.candleChoices]
theorem candidates_work_value (I : Instance) (C : Cache I) (c : Component) :
    (candidatesWork I C c).value=Preparation.candidates I C c := by
  simp only [candidatesWork,append_value,flat_value,range_value,map_value,live_work_value,candle_work_value,Preparation.candidates]
  cases h : mayPad c <;> simp [literal]
theorem vertex_work_value (I : Instance) (C : Cache I) :
    (vertexWork I C).value=Preparation.vertexCandidates I C := by
  simp only [vertexWork,append_value,flat_value,map_value,live_work_value,range_value,literal,Preparation.vertexCandidates]

theorem live_work_length (I : Instance) (C : Cache I) : (liveWork I C).value.length=C.critical.length+1 := by
  simp [live_work_value,Preparation.liveOptions]
theorem source_inner_length (I : Instance) (C : Cache I) (i : Nat) (l : Live) :
    (sourceInner I C i l).value.length=1+2*C.critical.length := by
  have h := Weighted.flat_length C.critical (fun f => [Code.firstLoss i l f,.firstDisable i l f]) 2
    (by intro f hf; rfl)
  rw [source_inner_value,List.length_cons,h]
  omega
theorem source_work_length (I : Instance) (C : Cache I) (i : Nat) :
    (sourceWork I C i).value.length=(C.critical.length+1)*(1+2*C.critical.length) := by
  have h := Weighted.flat_length (liveWork I C).value (fun l => (sourceInner I C i l).value)
    (1+2*C.critical.length) (by intro l hl; exact source_inner_length I C i l)
  simpa only [sourceWork,flat_value,live_work_length] using h
theorem repeat_work_length (I : Instance) (C : Cache I) (i : Nat) :
    (repeatWork I C i).value.length=6*C.critical.length := by
  have h := Weighted.flat_length C.critical
    (fun f => [Code.repeatLoss i false f,.repeatLoss i true f,.repeatDisable i false f,
      .repeatDisable i true f,.finishActive i false f,.finishActive i true f]) 6
    (by intro f hf; rfl)
  simpa only [repeatWork,flat_value,literal,Nat.mul_comm _ 6] using h

end Arithmetic
end Ohlc
