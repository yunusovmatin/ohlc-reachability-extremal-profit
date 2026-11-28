import Ohlc.CanonicalDedup
set_option autoImplicit false
namespace Ohlc
namespace CanonicalArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena

def raiseIndex (q : Nat) : Option Nat → BitWork (Option Nat)
  | none=>⟨none,4*fee q⟩
  | some i=>let next:=indexAddBits i 1; ⟨some next.value,next.bitOperations+8*fee q⟩

def lookupStored {q : Nat} (H : Heap q) (large : 12<2^q) : Nat → Word q → Vertex → BitWork (Option Nat)
  | 0,_,_=>⟨none,4*fee q⟩
  | n+1,ptr,x=>
    let read:=getVertex H large ptr
    let cmp:=equalVertex q x read.value.1
    if cmp.value then ⟨some 0,read.bitOperations+cmp.bitOperations+6*fee q⟩ else
      let tail:=lookupStored H large n read.value.2 x
      let raised:=raiseIndex q tail.value
      ⟨raised.value,read.bitOperations+cmp.bitOperations+tail.bitOperations+raised.bitOperations+6*fee q⟩

theorem lookup_stored_exact {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Vertex)
    (ptr : Word q) (rep : VerticesRep H large ptr xs) (x : Vertex) (mem : x∈xs) :
    (lookupStored H large xs.length ptr x).value=some (Bridge.locate xs x mem).val := by
  induction xs generalizing ptr with
  | nil=>exact False.elim (List.not_mem_nil mem)
  | cons y ys ih=>
    have h:=vertices_head H large ptr y ys rep
    dsimp only [lookupStored,List.length_cons]
    rw [h.1]
    by_cases eq : x=y
    · have yes:=(equal_vertex_value q x y).mpr eq
      rw [if_pos yes]; simp [Bridge.locate,eq]
    · have no : (equalVertex q x y).value=false := by
        cases out:(equalVertex q x y).value with
        | false=>rfl
        | true=>exact False.elim (eq ((equal_vertex_value q x y).mp out))
      have m : x∈ys := (List.mem_cons.mp mem).resolve_left eq
      simp [no,ih _ h.2 m,raiseIndex,indexAddBits,Bridge.locate,eq,Fin.succ]

theorem lookup_stored_absent {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Vertex)
    (ptr : Word q) (rep : VerticesRep H large ptr xs) (x : Vertex) (absent : x∉xs) :
    (lookupStored H large xs.length ptr x).value=none := by
  induction xs generalizing ptr with
  | nil=>rfl
  | cons y ys ih=>
    have h:=vertices_head H large ptr y ys rep
    have eq : x≠y := fun eq=>absent (List.mem_cons.mpr (Or.inl eq))
    have no : (equalVertex q x y).value=false := by
      cases out:(equalVertex q x y).value with
      | false=>rfl
      | true=>exact False.elim (eq ((equal_vertex_value q x y).mp out))
    dsimp only [lookupStored,List.length_cons]; rw [h.1]
    simp only [no,Bool.false_eq_true,if_false,ih _ h.2 (fun mem=>absent (List.mem_cons_of_mem y mem)),raiseIndex]

theorem lookup_stored_range {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Vertex)
    (ptr : Word q) (rep : VerticesRep H large ptr xs) (x : Vertex) (i : Nat)
    (hit : (lookupStored H large xs.length ptr x).value=some i) : i<xs.length := by
  by_cases m : x∈xs
  · have eq:=lookup_stored_exact H large xs ptr rep x m
    rw [eq] at hit
    have a:=Option.some.inj hit
    rw [←a]; exact (Bridge.locate xs x m).isLt
  · rw [lookup_stored_absent H large xs ptr rep x m] at hit; contradiction

theorem lookup_stored_cost {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Vertex)
    (ptr : Word q) (rep : VerticesRep H large ptr xs) (x : Vertex) (xf : VertexFits q x)
    (all : ∀v∈xs,VertexFits q v) (size : xs.length<2^q) :
    (lookupStored H large xs.length ptr x).bitOperations≤(50*xs.length+4)*fee q := by
  induction xs generalizing ptr with
  | nil=>exact Nat.le_refl _
  | cons y ys ih=>
    have h:=vertices_head H large ptr y ys rep
    have small : ys.length<2^q := by simp only [List.length_cons] at size; omega
    have t:=ih _ h.2 (fun z hz=>all z (List.mem_cons_of_mem y hz)) small
    have cmp:=equal_vertex_cost large x y xf (all y List.mem_cons_self)
    have raised : (raiseIndex q (lookupStored H large ys.length (getVertex H large ptr).value.2 x).value).bitOperations≤9*fee q := by
      cases result:(lookupStored H large ys.length (getVertex H large ptr).value.2 x).value with
      | none=>dsimp [raiseIndex]; omega
      | some i=>
        have r:=lookup_stored_range H large ys _ h.2 x i result
        have c:=nat_school_fee large i 1 (by omega) (by omega)
        dsimp only [raiseIndex,indexAddBits]; omega
    dsimp only [lookupStored,List.length_cons]
    rw [get_vertex_cost,h.1]
    split <;> simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at t ⊢ <;> omega

theorem lookup_stored_bits {q : Nat} (I : Instance) (b : Nat) (H : Heap q) (large : 12<2^q)
    (xs : List Vertex) (ptr : Word q) (rep : VerticesRep H large ptr xs) (x : Vertex) (mem : x∈xs) :
    (lookupStored H large xs.length ptr x).value=some (GraphBit.lookupBits I b xs x mem).value.val := by
  rw [GraphBit.lookup_bits_value,lookup_work_value]
  exact lookup_stored_exact H large xs ptr rep x mem

theorem lookup_stored_retrieval {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Vertex)
    (ptr : Word q) (rep : VerticesRep H large ptr xs) (x : Vertex) (mem : x∈xs) :
    ∃i : Fin xs.length,(lookupStored H large xs.length ptr x).value=some i.val ∧ xs[i.val]=x :=
  ⟨Bridge.locate xs x mem,lookup_stored_exact H large xs ptr rep x mem,Bridge.locate_value xs x mem⟩

end CanonicalArena
end Ohlc

