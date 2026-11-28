import Ohlc.PreparationListBits

set_option autoImplicit false
namespace Ohlc
namespace PrepareBit
open Weighted Tropical Total Preparation Arithmetic Bit

def makeBits {α : Type} (enc : α → Nat) (a : Nat) (x : α) : BitWork α := ⟨x,enc x+a+1⟩

def rangeLoopBits (a : Nat) : Nat → List Nat → BitWork (List Nat)
  | 0,acc => ⟨acc,a+2⟩
  | n+1,acc =>
    let tail := rangeLoopBits a n (n::acc)
    ⟨tail.value,tail.bitOperations+school (natWidth (n+1)) (natWidth 1)+natFieldBits n+4*a+12⟩

def rangeBits (a n : Nat) : BitWork (List Nat) := rangeLoopBits a n []

theorem range_loop_bits_value (a n : Nat) (acc : List Nat) :
    (rangeLoopBits a n acc).value=(rangeLoop n acc).value := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => simp only [rangeLoopBits,rangeLoop,ih]

theorem range_bits_value (a n : Nat) : (rangeBits a n).value=List.range n := by
  rw [rangeBits,range_loop_bits_value]
  exact range_value n

def liveBits (I : Instance) (C : Cache I) : BitWork (List Live) :=
  let a := addressWidth I
  consBits liveSize a .waiting (mapBits liveSize a (fun h => makeBits liveSize a (.active h)) C.critical)

def sourceInnerBits (I : Instance) (C : Cache I) (i : Nat) (l : Live) : BitWork (List Code) :=
  let a := addressWidth I
  consBits codeSize a (.noStop i l) (flatBits codeSize a
    (fun f => literalBits codeSize a [Code.firstLoss i l f,.firstDisable i l f]) C.critical)

def sourceBits (I : Instance) (C : Cache I) (i : Nat) : BitWork (List Code) :=
  let a := addressWidth I
  let ls := liveBits I C
  let result := flatBits codeSize a (sourceInnerBits I C i) ls.value
  ⟨result.value,ls.bitOperations+result.bitOperations+3*(a+1)⟩

def repeatBits (I : Instance) (C : Cache I) (i : Nat) : BitWork (List Code) :=
  let a := addressWidth I
  flatBits codeSize a (fun f => literalBits codeSize a
    [Code.repeatLoss i false f,.repeatLoss i true f,.repeatDisable i false f,
      .repeatDisable i true f,.finishActive i false f,.finishActive i true f]) C.critical

def candleBits (I : Instance) (C : Cache I) (i : Nat) : BitWork (List Code) :=
  let a := addressWidth I
  let s := sourceBits I C i
  let r := repeatBits I C i
  let f := literalBits codeSize a [Code.finishWaiting i]
  let rf := appendBits codeSize a r.value f.value
  let result := appendBits codeSize a s.value rf.value
  ⟨result.value,s.bitOperations+r.bitOperations+f.bitOperations+rf.bitOperations+result.bitOperations+8*(a+1)⟩

def candidatesBits (I : Instance) (C : Cache I) (c : Component) : BitWork (List Code) :=
  let a := addressWidth I
  let indices := rangeBits a C.size
  let candles := flatBits codeSize a (candleBits I C) indices.value
  let ls := liveBits I C
  let marks := mapBits codeSize a (fun l => makeBits codeSize a (.marking l)) ls.value
  let pad := if mayPad c then literalBits codeSize a [Code.padding c.terminal] else literalBits codeSize a []
  let first := appendBits codeSize a candles.value marks.value
  let result := appendBits codeSize a first.value pad.value
  ⟨result.value,indices.bitOperations+candles.bitOperations+ls.bitOperations+marks.bitOperations+
    pad.bitOperations+first.bitOperations+result.bitOperations+10*(a+1)⟩

def verticesBits (I : Instance) (C : Cache I) : BitWork (List Vertex) :=
  let a := addressWidth I
  let ls := liveBits I C
  let before := rangeBits a (C.size+1)
  let during := rangeBits a C.size
  let boundary := flatBits vertexSize a
    (fun i => mapBits vertexSize a (fun l => makeBits vertexSize a (.boundary i l)) ls.value) before.value
  let post := flatBits vertexSize a (fun i => literalBits vertexSize a [Vertex.postLoss i false,.postLoss i true]) during.value
  let ends := literalBits vertexSize a [Vertex.terminal .live,.terminal .nonloss,.terminal .loss]
  let last := appendBits vertexSize a post.value ends.value
  let result := appendBits vertexSize a boundary.value last.value
  ⟨result.value,ls.bitOperations+before.bitOperations+during.bitOperations+boundary.bitOperations+
    post.bitOperations+ends.bitOperations+last.bitOperations+result.bitOperations+10*(a+1)⟩

theorem live_bits_value (I : Instance) (C : Cache I) : (liveBits I C).value=(liveWork I C).value := by
  simp only [liveBits,liveWork,consBits,consWork,map_bits_value,map_value,makeBits]

theorem source_inner_bits_value (I : Instance) (C : Cache I) (i : Nat) (l : Live) :
    (sourceInnerBits I C i l).value=(sourceInner I C i l).value := by
  simp only [sourceInnerBits,sourceInner,consBits,consWork,flat_bits_value,flat_value,literal_bits_value,literal_value]

theorem source_bits_value (I : Instance) (C : Cache I) (i : Nat) : (sourceBits I C i).value=(sourceWork I C i).value := by
  simp only [sourceBits,sourceWork,flat_bits_value,flat_value,live_bits_value,source_inner_bits_value]

theorem repeat_bits_value (I : Instance) (C : Cache I) (i : Nat) : (repeatBits I C i).value=(repeatWork I C i).value := by
  simp only [repeatBits,repeatWork,flat_bits_value,flat_value,literal_bits_value,literal_value]

theorem candle_bits_value (I : Instance) (C : Cache I) (i : Nat) : (candleBits I C i).value=(candleWork I C i).value := by
  simp only [candleBits,candleWork,append_bits_value,append_value,source_bits_value,repeat_bits_value,literal_bits_value,literal_value]

theorem candidates_bits_value (I : Instance) (C : Cache I) (c : Component) :
    (candidatesBits I C c).value=(candidatesWork I C c).value := by
  simp only [candidatesBits,candidatesWork,append_bits_value,append_value,flat_bits_value,flat_value,
    map_bits_value,map_value,makeBits,range_bits_value,range_value,live_bits_value,candle_bits_value]
  cases flag : mayPad c <;> simp only [Bool.false_eq_true,if_false,if_true,literal_bits_value,literal_value]

theorem vertices_bits_value (I : Instance) (C : Cache I) : (verticesBits I C).value=(vertexWork I C).value := by
  simp only [verticesBits,vertexWork,append_bits_value,append_value,flat_bits_value,flat_value,map_bits_value,
    map_value,makeBits,range_bits_value,range_value,live_bits_value,literal_bits_value,literal_value]

end PrepareBit
end Ohlc
