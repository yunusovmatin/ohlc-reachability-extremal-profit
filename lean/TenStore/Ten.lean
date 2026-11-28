import TenStore.QueryBounds
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore PowerStore

structure Ten (α : Type) where
 a : α
 b : α
 c : α
 d : α
 e : α
 f : α
 g : α
 h : α
 i : α
 j : α

def get {α : Type} (t : Ten α) (k : Fin 10) : α:=
 match k.val with | 0=>t.a | 1=>t.b | 2=>t.c | 3=>t.d | 4=>t.e | 5=>t.f | 6=>t.g | 7=>t.h | 8=>t.i | _=>t.j

def map {α β : Type} (f : α→β) (t : Ten α) : Ten β:=⟨f t.a,f t.b,f t.c,f t.d,f t.e,f t.f,f t.g,f t.h,f t.i,f t.j⟩
def sum (t : Ten Nat) : Nat:=t.a+t.b+t.c+t.d+t.e+t.f+t.g+t.h+t.i+t.j

theorem get_map {α β : Type} (f : α→β) (t : Ten α) (i : Fin 10) : get (map f t) i=f (get t i) := by
 dsimp only [get,map];(repeat' split) <;> rfl

theorem sum_bound (t : Ten Nat) (C : Nat) (bound : ∀i,get t i≤C) : sum t≤10*C := by
 have a:=bound 0;have b:=bound 1;have c:=bound 2;have d:=bound 3;have e:=bound 4
 have f:=bound 5;have g:=bound 6;have h:=bound 7;have i:=bound 8;have j:=bound 9
 change t.a≤C at a;change t.b≤C at b;change t.c≤C at c;change t.d≤C at d;change t.e≤C at e
 change t.f≤C at f;change t.g≤C at g;change t.h≤C at h;change t.i≤C at i;change t.j≤C at j
 dsimp only [sum];omega

def componentAt (i : Fin 10) : Component:=
 match i.val with | 0=>.markedLive | 1=>.markedNonloss | 2=>.markedLoss | 3=>.markedLive | 4=>.markedNonloss | 5=>.markedLoss | 6=>.quotaNonloss | 7=>.quotaLoss | 8=>.quotaNonloss | _=>.quotaLoss

def signAt (i : Fin 10) : Bool:=
 match i.val with | 0=>false | 1=>false | 2=>false | 3=>true | 4=>true | 5=>true | 6=>false | 7=>false | _=>true

def expected (I : Instance) : Ten Weight:=
 ⟨componentValue I .markedLive false,componentValue I .markedNonloss false,componentValue I .markedLoss false,
  componentValue I .markedLive true,componentValue I .markedNonloss true,componentValue I .markedLoss true,
  componentValue I .quotaNonloss false,componentValue I .quotaLoss false,
  componentValue I .quotaNonloss true,componentValue I .quotaLoss true⟩

theorem expected_get (I : Instance) (i : Fin 10) : get (expected I) i=componentValue I (componentAt i) (signAt i) := by
 dsimp only [get,expected,componentAt,signAt]
 (repeat' split) <;> simp_all <;> try omega

structure QueryBundle (q : Nat) where
 heaps : Ten (Heap q)
 refs : Ten (Word q)
 bitOperations : Nat

def runTen (I : Instance) (b : Nat) (fit : InputFits I b) : QueryBundle (globalWidth I b):=
 let a:=fullQuery I b fit .markedLive false
 let bq:=fullQuery I b fit .markedNonloss false
 let c:=fullQuery I b fit .markedLoss false
 let d:=fullQuery I b fit .markedLive true
 let e:=fullQuery I b fit .markedNonloss true
 let f:=fullQuery I b fit .markedLoss true
 let g:=fullQuery I b fit .quotaNonloss false
 let h:=fullQuery I b fit .quotaLoss false
 let i:=fullQuery I b fit .quotaNonloss true
 let j:=fullQuery I b fit .quotaLoss true
 ⟨⟨a.heap,bq.heap,c.heap,d.heap,e.heap,f.heap,g.heap,h.heap,i.heap,j.heap⟩,
  ⟨a.value,bq.value,c.value,d.value,e.value,f.value,g.value,h.value,i.value,j.value⟩,
  a.bitOperations+bq.bitOperations+c.bitOperations+d.bitOperations+e.bitOperations+f.bitOperations+
   g.bitOperations+h.bitOperations+i.bitOperations+j.bitOperations+128*fee (globalWidth I b)⟩

theorem run_ten_at (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
 get (runTen I b fit).heaps i=(fullQuery I b fit (componentAt i) (signAt i)).heap ∧
 get (runTen I b fit).refs i=(fullQuery I b fit (componentAt i) (signAt i)).value := by
 dsimp only [get,runTen,componentAt,signAt]
 (repeat' split) <;> simp_all <;> try omega

theorem run_ten_rep (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
 ScalarRep (get (runTen I b fit).heaps i) (global_large I b) (get (runTen I b fit).refs i) (get (expected I) i) := by
 rw [(run_ten_at I b fit i).1,(run_ten_at I b fit i).2,expected_get]
 exact full_query_rep I b fit (componentAt i) (signAt i)

theorem run_ten_fits (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) : Fits (globalWidth I b) (get (expected I) i) := by
 rw [expected_get];exact full_query_fits I b fit _ _
end Ohlc.TenStore
