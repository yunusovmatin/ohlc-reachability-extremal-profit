import Ohlc.CachePrefix

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CacheArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend

def ProfileCursor {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (n : Nat) (d : Int) : Prop :=
  ∃xs,xs.length=n ∧ PricesRep H large ptr xs ∧ ∀p∈xs,ProfileFits q p d

theorem profile_cursor_head {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (n : Nat) (d : Int) (cert : ProfileCursor H large ptr (n+1) d) :
    ProfileFits q (getPrice H large ptr).value.1 d ∧
    ProfileCursor H large (getPrice H large ptr).value.2 n d := by
  obtain ⟨xs,len,rep,all⟩:=cert
  cases xs with
  | nil => simp at len
  | cons x xs =>
    have h:=price_list_head H large ptr x xs rep
    exact ⟨by rw [h.1]; exact all x List.mem_cons_self,
      xs,by simp only [List.length_cons] at len; omega,h.2,
      fun z hz=>all z (List.mem_cons_of_mem x hz)⟩

structure ProfilesStage {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (n : Nat) (d : Int) where
  result : Action q (Word q)
  next_eq : result.heap.next=H.next+6*n
  words_eq : result.heap.allocatedWords=H.allocatedWords+30*n
  extended : Extension H result.heap
  represented : ∀xs,PricesRep H large ptr xs → xs.length=n →
    PricesRep result.heap large result.value (xs.flatMap (fun p=>profileValues p d))
  charge : result.bitOperations≤(250*n+4)*fee q

def assembleProfiles {q : Nat} (H : Heap q) (large : 12<2^q) (d : Int)
    (n : Nat) (ptr : Word q) (read : BitWork (Int × Word q)) (read_eq : read=getPrice H large ptr)
    (tail : ProfilesStage H large read.value.2 n d)
    (block : PrefixStage tail.result.heap large (profileValues read.value.1 d) tail.result.value 220) :
    ProfilesStage H large ptr (n+1) d :=
  ⟨⟨block.result.value,block.result.heap,read.bitOperations+tail.result.bitOperations+block.result.bitOperations+10*fee q⟩,
    by rw [block.next_eq,tail.next_eq]; simp only [profileValues,List.length_cons,List.length_nil,Nat.mul_add]; omega,
    by rw [block.words_eq,tail.words_eq]; simp only [profileValues,List.length_cons,List.length_nil,Nat.mul_add]; omega,
    by exact @extension_trans q H tail.result.heap block.result.heap tail.extended block.extended,
    by
      intro xs rep len
      cases xs with
      | nil => simp at len
      | cons x xs =>
        have h:=price_list_head H large ptr x xs rep
        rw [←read_eq] at h
        have size : xs.length=n := by simp only [List.length_cons] at len; omega
        have t:=tail.represented xs h.2 size
        have b:=block.represented _ t
        simpa only [List.flatMap_cons,h.1] using b,
    by
      have t:=tail.charge; have b:=block.charge
      have r : read.bitOperations=9*fee q := by rw [read_eq,get_price_cost]
      rw [r]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *
      omega⟩

attribute [irreducible] assembleProfiles

def profilesStep {q : Nat} (H : Heap q) (large : 12<2^q) (d : Int) (dfit : Fits q (.finite d))
    (n : Nat) (ptr : Word q) (cert : ProfileCursor H large ptr (n+1) d)
    (read : BitWork (Int × Word q)) (read_eq : read=getPrice H large ptr)
    (tail : ProfilesStage H large read.value.2 n d) (room : H.next+6*(n+1)<2^q) :
    ProfilesStage H large ptr (n+1) d :=
  let headCert:=profile_cursor_head H large ptr n d cert
  let block:=profileBlock tail.result.heap large read.value.1 d
    (by rw [read_eq]; exact headCert.1) dfit tail.result.value (by
      rw [tail.next_eq]; simp only [Nat.mul_add] at room; omega)
  assembleProfiles H large d n ptr read read_eq tail block

attribute [irreducible] profilesStep

/-- Recursion follows a measured numeric count and stored tail words only.
    The cursor certificate is Prop and is never decoded to obtain values. -/
def profilesStage {q : Nat} (H : Heap q) (large : 12<2^q) (d : Int) (dfit : Fits q (.finite d)) :
    (n : Nat) → (ptr : Word q) → ProfileCursor H large ptr n d →
    H.next+6*n<2^q → ProfilesStage H large ptr n d
  | 0,ptr,_,_ => ⟨⟨zeroWord q,H,4*fee q⟩,by simp,by simp,extension_refl H,
      by intro xs rep len; have eq:=List.length_eq_zero_iff.mp len; subst xs; exact .nil,by simp⟩
  | n+1,ptr,cert,room =>
    let read:=getPrice H large ptr
    let headCert:=profile_cursor_head H large ptr n d cert
    let tail:=profilesStage H large d dfit n read.value.2 headCert.2 (by
      simp only [Nat.mul_add] at room; omega)
    profilesStep H large d dfit n ptr cert read rfl tail room

attribute [irreducible] profilesStage

theorem profiles_stage_exact {q : Nat} (H : Heap q) (large : 12<2^q) (d : Int) (dfit : Fits q (.finite d))
    (n : Nat) (ptr : Word q) (cert : ProfileCursor H large ptr n d) (room : H.next+6*n<2^q)
    (xs : List Int) (rep : PricesRep H large ptr xs) (len : xs.length=n) :
    PricesRep (profilesStage H large d dfit n ptr cert room).result.heap large
      (profilesStage H large d dfit n ptr cert room).result.value (profiles d xs).value := by
  have h:=(profilesStage H large d dfit n ptr cert room).represented xs rep len
  simpa only [profiles_value,profileValues] using h

theorem raw_word_fits (I : Instance) (b : Nat) (fit : InputFits I b) (x : Int)
    (mem : x∈rawCritical (observedPrices I.bars) I.params.E I.params.d) :
    Fits (globalWidth I b) (.finite x) := by
  have width:=raw_critical_width I b fit x mem
  have abs:=int_magnitude x (b+4) width
  have pow:=Nat.pow_le_pow_right (by decide : 0<2) (global_width_covers_price I b)
  exact Nat.lt_of_lt_of_le abs pow

theorem input_profiles_fit (I : Instance) (b : Nat) (fit : InputFits I b) :
    ∀p∈observedPrices I.bars,ProfileFits (globalWidth I b) p I.params.d := by
  intro p hp x hx
  apply raw_word_fits I b fit x
  change x∈[I.params.E,I.params.E+I.params.d-1,I.params.E+I.params.d] ++
    (observedPrices I.bars).flatMap (fun p=>[p-1,p,p+1,p+I.params.d-1,p+I.params.d,p+I.params.d+1])
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,hx⟩)

theorem input_entry_fit (I : Instance) (b : Nat) (fit : InputFits I b) :
    Fits (globalWidth I b) (.finite I.params.E) ∧
    Fits (globalWidth I b) (.finite (I.params.E+I.params.d-1)) ∧
    Fits (globalWidth I b) (.finite (I.params.E+I.params.d)) := by
  refine ⟨raw_word_fits I b fit _ ?_,raw_word_fits I b fit _ ?_,raw_word_fits I b fit _ ?_⟩
  all_goals simp [rawCritical]

end CacheArena
end Ohlc
