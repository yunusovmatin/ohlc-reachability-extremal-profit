import PostShape.Entry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
namespace Ohlc.PostShape
open Weighted Storage Bit Arena Tropical CompleteVerifier GuardedVerifier
open SingleQuery StoredNodes ChargedGraph Continuation RecordStore WitnessCertificate
attribute [local irreducible] scoreCached scoreWork finish configuredNodesAt CanonicalProducer.prepareForShape

theorem finish_some_score (F charge : Nat) (nodes : BitWork Progress)
    (score : Unit → BitWork Weight) (check : Weight → BitWork Bool) (z : Weight)
    (h : (finish F charge nodes score check).value=some z) : (score ()).value=z := by
  unfold finish at h
  dsimp only at h
  split at h
  · split at h
    · exact Option.some.inj h
    · exact Option.noConfusion h
  · exact Option.noConfusion h

theorem header_some_score (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat) (hdr : QueryHeader (globalWidth I b+1))
    (backed : advance base hdr≤x.words.size) (space : 22*headerCount hdr+2<2^(globalWidth I b+1))
    (w : Nat) (same : w=globalWidth I b) (z : Weight)
    (h : (headerObserved I b fit id x base hdr backed space w same).value=some z) :
    (scoreWork I b fit id).value=z := by
  unfold headerObserved at h
  dsimp only at h
  split at h
  · have v : (scoreCached I b fit id w same).value=z :=
      finish_some_score _ _ _ (fun _=>scoreCached I b fit id w same) _ z h
    exact (congrArg BitWork.value (score_cached_exact I b fit id w same)).symm.trans v
  · exact Option.noConfusion h

theorem evaluate_some_score (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (cap : Nat) (ce : cap=2^(globalWidth I b+1)) (F w : Nat) (same : w=globalWidth I b)
    (z : Weight) (eq : (evaluateObserved I b fit i x H d cap ce F w same).value=some z) :
    (scoreWork I b fit i).value=z := by
  unfold evaluateObserved at eq
  dsimp only at eq
  split at eq
  · exact Option.noConfusion eq
  · split at eq
    · exact header_some_score I b fit i x _ _ _ _ w same z eq
    · exact Option.noConfusion eq

theorem score_width_fits (q : Nat) (z : Weight) (bound : wordWidth z≤q) : Fits q z := by
  cases z with
  | infinity => trivial
  | finite z =>
    change 1+(1+natWidth z.natAbs)≤q at bound
    exact nat_magnitude_of_width _ _ (by omega)

structure OptionalPacket (q : Nat) where
  present : Word q
  payload : Wire q

def optionalDecode {q : Nat} (p : OptionalPacket q) : Option Weight :=
  if p.present.val=0 then none else some (decodeWire p.payload)

def optionalEncode {q : Nat} (large : 12<2^q) (v : Option Weight)
    (fits : ∀ z, v=some z → Fits q z) : OptionalPacket q :=
  match v with
  | none => ⟨zeroWord q,infinityWire q⟩
  | some z => ⟨⟨1,by omega⟩,encodeWeight q (by omega) z (fits z rfl)⟩

theorem optional_roundtrip {q : Nat} (large : 12<2^q) (v : Option Weight)
    (fits : ∀ z, v=some z → Fits q z) :
    optionalDecode (optionalEncode large v fits)=v := by
  cases v with
  | none => rfl
  | some z => simp [optionalDecode,optionalEncode,decode_encode_weight]

def optionalField {q : Nat} (p : OptionalPacket q) (i : Fin 3) : Word q :=
  match i.val with | 0 => p.present | 1 => p.payload.tag | _ => p.payload.payload

def putOptional {q : Nat} (large : 12<2^q) (v : Option Weight)
    (fits : ∀ z, v=some z → Fits q z) : Action q (Word q) :=
  let p := optionalEncode large v fits
  let out := allocate (emptyHeap q) ⟨12,large⟩ 3 (by omega) (by change 2<2^q;omega)
    (fun i=>⟨optionalField p i,2*fee q⟩)
  ⟨out.value,out.heap,out.bitOperations+16*fee q⟩

def readOptional {q : Nat} (H : Heap q) (large : 12<2^q) (p : Word q) : BitWork (Option Weight) :=
  let a := readWord H p ⟨2,by omega⟩
  let b := readWord H p ⟨3,by omega⟩
  let c := readWord H p ⟨4,by omega⟩
  ⟨optionalDecode ⟨a.value,⟨b.value,c.value⟩⟩,
    a.bitOperations+b.bitOperations+c.bitOperations+12*fee q⟩

attribute [local irreducible] allocate

theorem optional_store_contract {q : Nat} (large : 12<2^q) (v : Option Weight)
    (fits : ∀ z, v=some z → Fits q z) :
    let out := putOptional large v fits
    (readOptional out.heap large out.value).value=v ∧
    out.value.val=1 ∧ out.heap.next=2 ∧ out.heap.allocatedWords=5 ∧
    out.bitOperations≤33*fee q ∧
    (readOptional out.heap large out.value).bitOperations=15*fee q := by
  unfold putOptional
  dsimp only
  let p := optionalEncode large v fits
  let f := fun i : Fin 3 => (⟨optionalField p i,2*fee q⟩ : BitWork (Word q))
  let o := allocate (emptyHeap q) (⟨12,large⟩ : Word q) 3 (by omega)
    (by change 2<2^q; omega) f
  have a := allocate_payload (emptyHeap q) (⟨12,large⟩ : Word q) 3 (by omega)
    (by change 2<2^q; omega) f 0
  have b := allocate_payload (emptyHeap q) (⟨12,large⟩ : Word q) 3 (by omega)
    (by change 2<2^q; omega) f 1
  have c := allocate_payload (emptyHeap q) (⟨12,large⟩ : Word q) 3 (by omega)
    (by change 2<2^q; omega) f 2
  change o.heap.memory o.value ⟨2,by omega⟩=p.present at a
  change o.heap.memory o.value ⟨3,by omega⟩=p.payload.tag at b
  change o.heap.memory o.value ⟨4,by omega⟩=p.payload.payload at c
  have written : (readOptional o.heap large o.value).value=v := by
    change optionalDecode ⟨o.heap.memory o.value ⟨2,by omega⟩,
      ⟨o.heap.memory o.value ⟨3,by omega⟩,o.heap.memory o.value ⟨4,by omega⟩⟩⟩=v
    rw [a,b,c]
    exact optional_roundtrip large v fits
  have cost := allocate_cost (emptyHeap q) (⟨12,large⟩ : Word q) 3 (by omega)
    (by change 2<2^q; omega) f (2*fee q) (fun _ => Nat.le_refl _)
  refine ⟨written,?_,?_,?_,?_,?_⟩
  · change o.value.val=1
    exact allocate_id (emptyHeap q) (⟨12,large⟩ : Word q) 3 (by omega)
      (by change 2<2^q; omega) f
  · change o.heap.next=(emptyHeap q).next+1
    exact allocate_next (emptyHeap q) (⟨12,large⟩ : Word q) 3 (by omega)
      (by change 2<2^q; omega) f
  · change o.heap.allocatedWords=(emptyHeap q).allocatedWords+3+2
    exact allocate_words (emptyHeap q) (⟨12,large⟩ : Word q) 3 (by omega)
      (by change 2<2^q; omega) f
  · change o.bitOperations+16*fee q≤_
    change o.bitOperations≤3*(2*fee q+2*fee q)+5*fee q at cost
    omega
  · simp only [readOptional,readWord,Nat.add_mul]
    omega

end Ohlc.PostShape
