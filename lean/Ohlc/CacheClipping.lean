import Ohlc.CacheProfiles

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CacheArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend

def PriceCursor {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (n : Nat) : Prop :=
  ∃xs,xs.length=n ∧ PricesRep H large ptr xs ∧ ∀x∈xs,Fits q (.finite x)

theorem price_cursor_head {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (n : Nat)
    (cert : PriceCursor H large ptr (n+1)) : Fits q (.finite (getPrice H large ptr).value.1) ∧
    PriceCursor H large (getPrice H large ptr).value.2 n := by
  obtain ⟨xs,len,rep,all⟩:=cert
  cases xs with
  | nil => simp at len
  | cons x xs =>
    have h:=price_list_head H large ptr x xs rep
    exact ⟨by rw [h.1]; exact all x List.mem_cons_self,
      xs,by simp only [List.length_cons] at len; omega,h.2,
      fun z hz=>all z (List.mem_cons_of_mem x hz)⟩

/-- Both comparisons are separate charged scalar calls before conjunction. -/
def clipDecision (q : Nat) (E G x : Int) : BitWork Bool :=
  let lower:=compareBits E x
  let upper:=compareBits x G
  ⟨lower.value && upper.value,lower.bitOperations+upper.bitOperations+4*fee q⟩

theorem clip_decision_value (q : Nat) (E G x : Int) :
    (clipDecision q E G x).value=true ↔ E≤x ∧ x≤G := by
  simp only [clipDecision,compareBits,Bool.and_eq_true,decide_eq_true_eq]

theorem clip_decision_cost {q : Nat} (large : 12<2^q) (E G x : Int)
    (efit : Fits q (.finite E)) (gfit : Fits q (.finite G)) (xfit : Fits q (.finite x)) :
    (clipDecision q E G x).bitOperations≤6*fee q := by
  have l:=fits_school_fee large E x efit xfit
  have u:=fits_school_fee large x G xfit gfit
  dsimp only [clipDecision,compareBits]; omega

structure ClipStage {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (n : Nat) (E G : Int) where
  result : Action q (Word q × Nat)
  count_le : result.value.2≤n
  next_eq : result.heap.next=H.next+result.value.2
  words_eq : result.heap.allocatedWords=H.allocatedWords+5*result.value.2
  extended : Extension H result.heap
  represented : ∀xs,PricesRep H large ptr xs → xs.length=n →
    PricesRep result.heap large result.value.1 (xs.filter (fun x=>decide (E≤x ∧ x≤G))) ∧
      result.value.2=(xs.filter (fun x=>decide (E≤x ∧ x≤G))).length
  charge : result.bitOperations≤(60*n+4)*fee q

def acceptedClip {q : Nat} (H : Heap q) (large : 12<2^q) (E G : Int)
    (n : Nat) (ptr : Word q) (read : BitWork (Int × Word q)) (read_eq : read=getPrice H large ptr)
    (decision : BitWork Bool) (decision_eq : decision=clipDecision q E G read.value.1)
    (decision_cost : decision.bitOperations≤6*fee q) (yes : decision.value=true)
    (tail : ClipStage H large read.value.2 n E G)
    (nodes : PrefixStage tail.result.heap large [read.value.1] tail.result.value.1 35) :
    ClipStage H large ptr (n+1) E G :=
  ⟨⟨(nodes.result.value,tail.result.value.2+1),nodes.result.heap,
      read.bitOperations+decision.bitOperations+tail.result.bitOperations+nodes.result.bitOperations+10*fee q⟩,
    by change tail.result.value.2+1≤n+1; have h:=tail.count_le; omega,
    by rw [nodes.next_eq,tail.next_eq]; simp only [List.length_cons,List.length_nil]; omega,
    by rw [nodes.words_eq,tail.words_eq]; simp only [List.length_cons,List.length_nil]; omega,
    by exact @extension_trans q H tail.result.heap nodes.result.heap tail.extended nodes.extended,
    by
      intro xs rep len
      cases xs with
      | nil => simp at len
      | cons x xs =>
        have h:=price_list_head H large ptr x xs rep
        rw [←read_eq] at h
        have size : xs.length=n := by simp only [List.length_cons] at len; omega
        have t:=tail.represented xs h.2 size
        have keep : E≤x ∧ x≤G := by
          have k:=(clip_decision_value q E G read.value.1).mp (by rw [←decision_eq]; exact yes)
          simpa only [h.1] using k
        have b:=nodes.represented _ t.1
        refine ⟨?_,?_⟩
        · simpa [List.filter_cons,keep,h.1] using b
        · simp only [List.filter_cons,keep,decide_true,if_true,List.length_cons]
          exact congrArg (fun n=>n+1) t.2,
    by
      have t:=tail.charge; have b:=nodes.charge
      have r : read.bitOperations=9*fee q := by rw [read_eq,get_price_cost]
      rw [r]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega⟩

attribute [irreducible] acceptedClip

def rejectedClip {q : Nat} (H : Heap q) (large : 12<2^q) (E G : Int)
    (n : Nat) (ptr : Word q) (read : BitWork (Int × Word q)) (read_eq : read=getPrice H large ptr)
    (decision : BitWork Bool) (decision_eq : decision=clipDecision q E G read.value.1)
    (decision_cost : decision.bitOperations≤6*fee q) (no : ¬decision.value=true)
    (tail : ClipStage H large read.value.2 n E G) : ClipStage H large ptr (n+1) E G :=
  ⟨⟨tail.result.value,tail.result.heap,
      read.bitOperations+decision.bitOperations+tail.result.bitOperations+10*fee q⟩,
    by change tail.result.value.2≤n+1; have h:=tail.count_le; omega,tail.next_eq,tail.words_eq,tail.extended,
    by
      intro xs rep len
      cases xs with
      | nil => simp at len
      | cons x xs =>
        have h:=price_list_head H large ptr x xs rep
        rw [←read_eq] at h
        have size : xs.length=n := by simp only [List.length_cons] at len; omega
        have t:=tail.represented xs h.2 size
        have skip : ¬(E≤x ∧ x≤G) := by
          intro keep
          have eq : read.value.1=x:=h.1
          apply no
          rw [decision_eq]
          apply (clip_decision_value q E G read.value.1).mpr
          rw [eq]; exact keep
        simpa [List.filter_cons,skip] using t,
    by
      have t:=tail.charge
      have r : read.bitOperations=9*fee q := by rw [read_eq,get_price_cost]
      rw [r]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega⟩

attribute [irreducible] rejectedClip

def clipStep {q : Nat} (H : Heap q) (large : 12<2^q) (E G : Int)
    (efit : Fits q (.finite E)) (gfit : Fits q (.finite G)) (n : Nat) (ptr : Word q)
    (read : BitWork (Int × Word q)) (read_eq : read=getPrice H large ptr)
    (xfit : Fits q (.finite read.value.1)) (tail : ClipStage H large read.value.2 n E G)
    (room : H.next+(n+1)<2^q) : ClipStage H large ptr (n+1) E G :=
  let decision:=clipDecision q E G read.value.1
  if yes : decision.value=true then
    let nodes:=prepend tail.result.heap large [] tail.result.value.1 4
      (emptyPrefix tail.result.heap large tail.result.value.1) read.value.1 xfit (by
        change tail.result.heap.next+1<2^q
        have cnt:=tail.count_le
        rw [tail.next_eq]; omega)
    acceptedClip H large E G n ptr read read_eq decision rfl
      (clip_decision_cost large E G read.value.1 efit gfit xfit) yes tail nodes
  else rejectedClip H large E G n ptr read read_eq decision rfl
    (clip_decision_cost large E G read.value.1 efit gfit xfit) yes tail

attribute [irreducible] clipStep

def clippingStage {q : Nat} (H : Heap q) (large : 12<2^q) (E G : Int)
    (efit : Fits q (.finite E)) (gfit : Fits q (.finite G)) :
    (n : Nat) → (ptr : Word q) → PriceCursor H large ptr n →
    H.next+n<2^q → ClipStage H large ptr n E G
  | 0,ptr,_,_ => ⟨⟨(zeroWord q,0),H,4*fee q⟩,by exact Nat.le_refl 0,by simp,by simp,extension_refl H,
      by intro xs rep len; have eq:=List.length_eq_zero_iff.mp len; subst xs; exact ⟨.nil,rfl⟩,by simp⟩
  | n+1,ptr,cert,room =>
    let read:=getPrice H large ptr
    let certHead:=price_cursor_head H large ptr n cert
    let tail:=clippingStage H large E G efit gfit n read.value.2 certHead.2 (by omega)
    clipStep H large E G efit gfit n ptr read rfl certHead.1 tail room

attribute [irreducible] clippingStage

theorem clipping_stage_exact {q : Nat} (H : Heap q) (large : 12<2^q) (E G : Int)
    (efit : Fits q (.finite E)) (gfit : Fits q (.finite G)) (n : Nat) (ptr : Word q)
    (cert : PriceCursor H large ptr n) (room : H.next+n<2^q)
    (xs : List Int) (rep : PricesRep H large ptr xs) (len : xs.length=n) :
    PricesRep (clippingStage H large E G efit gfit n ptr cert room).result.heap large
      (clippingStage H large E G efit gfit n ptr cert room).result.value.1 (clipped E G xs).value := by
  rw [clipped_value]
  exact ((clippingStage H large E G efit gfit n ptr cert room).represented xs rep len).1

end CacheArena
end Ohlc
