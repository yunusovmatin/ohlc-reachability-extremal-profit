import TenStore.Readout
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore PowerStore

def aggregate (q : Nat) (v : Ten Weight) : BitWork Scatter.Results:=
 let lt:=chooseBits v.b v.c
 let ml:=chooseBits v.a lt.value
 let ht:=maxBits q v.e v.f
 let mh:=maxBits q v.d ht.value
 let ql:=chooseBits v.g v.h
 let qh:=maxBits q v.i v.j
 let empty:=infinityBits q ql.value
 ⟨⟨ml.value,mh.value,ql.value,qh.value,empty.value⟩,
  lt.bitOperations+ml.bitOperations+ht.bitOperations+mh.bitOperations+ql.bitOperations+qh.bitOperations+empty.bitOperations+64*fee q⟩

theorem aggregate_value (q : Nat) (v : Ten Weight) : (aggregate q v).value=assembledValue v:=rfl

theorem aggregate_fits {q : Nat} (v : Ten Weight) (fit : ∀i,Fits q (get v i)) : ResultFits q (aggregate q v).value := by
 have a : Fits q v.a:=fit 0;have b : Fits q v.b:=fit 1;have c : Fits q v.c:=fit 2
 have d : Fits q v.d:=fit 3;have e : Fits q v.e:=fit 4;have f : Fits q v.f:=fit 5
 have g : Fits q v.g:=fit 6;have h : Fits q v.h:=fit 7;have i : Fits q v.i:=fit 8;have j : Fits q v.j:=fit 9
 exact ⟨choose_fits _ _ a (choose_fits _ _ b c),max_fits _ _ d (max_fits _ _ e f),choose_fits _ _ g h,max_fits _ _ i j⟩

theorem aggregate_cost {q : Nat} (large : 12<2^q) (v : Ten Weight) (fit : ∀i,Fits q (get v i)) :
 (aggregate q v).bitOperations≤256*fee q := by
 have a : Fits q v.a:=fit 0;have b : Fits q v.b:=fit 1;have c : Fits q v.c:=fit 2
 have d : Fits q v.d:=fit 3;have e : Fits q v.e:=fit 4;have f : Fits q v.f:=fit 5
 have g : Fits q v.g:=fit 6;have h : Fits q v.h:=fit 7;have i : Fits q v.i:=fit 8;have j : Fits q v.j:=fit 9
 have lt:=choose_bits_cost large v.b v.c b c
 have ml:=choose_bits_cost large v.a (choose v.b v.c) a (choose_fits _ _ b c)
 have ht:=max_bits_cost large v.e v.f e f
 have mh:=max_bits_cost large v.d (maxChoose v.e v.f) d (max_fits _ _ e f)
 have ql:=choose_bits_cost large v.g v.h g h
 have qh:=max_bits_cost large v.i v.j i j
 change (chooseBits v.b v.c).bitOperations+(chooseBits v.a (choose v.b v.c)).bitOperations+
  (maxBits q v.e v.f).bitOperations+(maxBits q v.d (maxChoose v.e v.f)).bitOperations+
  (chooseBits v.g v.h).bitOperations+(maxBits q v.i v.j).bitOperations+4*fee q+64*fee q≤_
 omega

def loadTen {q : Nat} (heaps : Ten (Heap q)) (H : Heap q) (large : 12<2^q) (space : 22<2^q)
 (ref : Word q) (valid : ValidDirectory H space ref) : BitWork (Ten Weight):=
 let a:=routeScalar heaps H large space ref 0 valid
 let b:=routeScalar heaps H large space ref 1 valid
 let c:=routeScalar heaps H large space ref 2 valid
 let d:=routeScalar heaps H large space ref 3 valid
 let e:=routeScalar heaps H large space ref 4 valid
 let f:=routeScalar heaps H large space ref 5 valid
 let g:=routeScalar heaps H large space ref 6 valid
 let h:=routeScalar heaps H large space ref 7 valid
 let i:=routeScalar heaps H large space ref 8 valid
 let j:=routeScalar heaps H large space ref 9 valid
 ⟨⟨a.value,b.value,c.value,d.value,e.value,f.value,g.value,h.value,i.value,j.value⟩,
  a.bitOperations+b.bitOperations+c.bitOperations+d.bitOperations+e.bitOperations+f.bitOperations+
   g.bitOperations+h.bitOperations+i.bitOperations+j.bitOperations+64*fee q⟩

theorem load_ten_value {q : Nat} (heaps : Ten (Heap q)) (H : Heap q) (large : 12<2^q) (space : 22<2^q)
 (ref : Word q) (valid : ValidDirectory H space ref) (refs : Ten (Word q)) (node : DirectoryRep H space ref refs)
 (v : Ten Weight) (rep : ∀i,ScalarRep (get heaps i) large (get refs i) (get v i)) :
 (loadTen heaps H large space ref valid).value=v := by
 dsimp only [loadTen]
 rw [route_scalar_value heaps H large space ref 0 valid refs node (get v 0) (rep 0),
  route_scalar_value heaps H large space ref 1 valid refs node (get v 1) (rep 1),
  route_scalar_value heaps H large space ref 2 valid refs node (get v 2) (rep 2),
  route_scalar_value heaps H large space ref 3 valid refs node (get v 3) (rep 3),
  route_scalar_value heaps H large space ref 4 valid refs node (get v 4) (rep 4),
  route_scalar_value heaps H large space ref 5 valid refs node (get v 5) (rep 5),
  route_scalar_value heaps H large space ref 6 valid refs node (get v 6) (rep 6),
  route_scalar_value heaps H large space ref 7 valid refs node (get v 7) (rep 7),
  route_scalar_value heaps H large space ref 8 valid refs node (get v 8) (rep 8),
  route_scalar_value heaps H large space ref 9 valid refs node (get v 9) (rep 9)]
 rfl

theorem load_ten_cost {q : Nat} (heaps : Ten (Heap q)) (H : Heap q) (large : 12<2^q) (space : 22<2^q)
 (ref : Word q) (valid : ValidDirectory H space ref) : (loadTen heaps H large space ref valid).bitOperations=464*fee q := by
 simp only [loadTen,route_scalar_cost];omega
end Ohlc.TenStore
