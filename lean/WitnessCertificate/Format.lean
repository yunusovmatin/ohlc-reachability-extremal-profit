import WitnessCertificate.QueryExact
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Bit Weighted Tropical WitnessFinish MatrixStore

def rootFields {w : Nat} (p : RootPacket w) : List (Word w) :=
  [p.present,p.key.kind,p.key.stage,p.key.start,p.key.finish,p.count,p.gain.tag,p.gain.payload]

def headerFields {w : Nat} (h : QueryHeader w) : List (Word w) :=
  [h.id,h.component,h.negative,h.padding,h.dimension,h.stages,h.budget]++rootFields h.terminal

def headerOfFields {w : Nat} : List (Word w) → Option (QueryHeader w)
  | [i,c,s,p,n,d,k,b,t,a,u,v,r,g,h] => some ⟨i,c,s,p,n,d,k,⟨b,⟨t,a,u,v⟩,r,⟨g,h⟩⟩⟩
  | _ => none

theorem header_fields_roundtrip {w : Nat} (p : QueryHeader w) :
    headerOfFields (headerFields p)=some p := by
  rcases p with ⟨i,c,s,p,n,d,k,⟨b,⟨t,a,u,v⟩,r,⟨g,h⟩⟩⟩
  rfl

theorem header_fields_length {w : Nat} (p : QueryHeader w) : (headerFields p).length=15 := rfl

structure OutputPacket (w : Nat) where
  version : Word w
  width : Word w
  queries : Word w
  markedLoId : Word w
  markedHiId : Word w
  quotaLoId : Word w
  quotaHiId : Word w
  results : TenStore.ResultPacket w

def outputFields {w : Nat} (p : OutputPacket w) : List (Word w) :=
  let r := p.results
  [p.version,p.width,p.queries,p.markedLoId,p.markedHiId,p.quotaLoId,p.quotaHiId,
   r.markedLo.tag,r.markedLo.payload,r.markedHi.tag,r.markedHi.payload,r.quotaLo.tag,r.quotaLo.payload,
   r.quotaHi.tag,r.quotaHi.payload,r.empty]

def outputOfFields {w : Nat} : List (Word w) → Option (OutputPacket w)
  | [v,wc,t,a,b,c,d,x,xp,y,yp,z,zp,u,up,e] => some ⟨v,wc,t,a,b,c,d,⟨⟨x,xp⟩,⟨y,yp⟩,⟨z,zp⟩,⟨u,up⟩,e⟩⟩
  | _ => none

theorem output_fields_roundtrip {w : Nat} (p : OutputPacket w) :
    outputOfFields (outputFields p)=some p := by
  rcases p with ⟨v,wc,t,a,b,c,d,⟨⟨x,xp⟩,⟨y,yp⟩,⟨z,zp⟩,⟨u,up⟩,e⟩⟩
  rfl

theorem output_fields_length {w : Nat} (p : OutputPacket w) : (outputFields p).length=16 := rfl

structure CertificateImage (w : Nat) where
  output : OutputPacket w
  queries : List (QueryImage w)

def queryWords {w : Nat} (a : QueryImage w) : List (Word w) :=
  headerFields a.hdr ++ a.cells.flatMap slotFields

def certificateWords {w : Nat} (p : CertificateImage w) : List (Word w) :=
  outputFields p.output ++ p.queries.flatMap queryWords

def serialize {w : Nat} (p : CertificateImage w) : List Bool :=
  wordStream (certificateWords p)

theorem word_stream_append {w : Nat} (a b : List (Word w)) :
    wordStream (a++b)=wordStream a++wordStream b := by
  induction a with
  | nil => rfl
  | cons p ps ih =>
    change wordBits w p.val++wordStream (ps++b)=(wordBits w p.val++wordStream ps)++wordStream b
    rw [ih,List.append_assoc]

def takeSlots (w : Nat) : Nat → List Bool → Option (List (SlotPacket w) × List Bool)
  | 0,bs => some ([],bs)
  | d+1,bs => match takeWords w 22 bs with
    | none => none
    | some (ws,tail) => match slotOfFields ws with
      | none => none
      | some p => (takeSlots w d tail).map (fun (ps,rest) => (p::ps,rest))

theorem take_slots_roundtrip {w : Nat} (ps : List (SlotPacket w)) (tail : List Bool) :
    takeSlots w ps.length (wordStream (ps.flatMap slotFields)++tail)=some (ps,tail) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,word_stream_append,List.append_assoc]
    have h := take_words_append (slotFields p) (wordStream (ps.flatMap slotFields)++tail)
    rw [slot_fields_length] at h
    simp only [List.length_cons,takeSlots,h,slot_fields_roundtrip,ih,Option.map_some]

def HeaderOK {w : Nat} (large : 12<2^w) (i : Fin 10) (h : QueryHeader w) : Prop :=
  h.id.val=i.val ∧ h.component.val=componentNumber (TenStore.componentAt i) ∧
  h.negative.val=(if TenStore.signAt i then 1 else 0) ∧ h.padding.val=1 ∧
  (parseRoot large h.dimension.val h.stages.val h.terminal).isSome=true

instance {w : Nat} (large : 12<2^w) (i : Fin 10) (h : QueryHeader w) : Decidable (HeaderOK large i h) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def takeQuery {w : Nat} (large : 12<2^w) (i : Fin 10) (bs : List Bool) : Option (QueryImage w × List Bool) :=
  match takeWords w 15 bs with
  | none => none
  | some (ws,tail) => match headerOfFields ws with
    | none => none
    | some h =>
      if HeaderOK large i h then
        match takeSlots w ((h.stages.val+2)*(h.dimension.val*h.dimension.val)) tail with
        | none => none
        | some (nodes,rest) =>
          if (decodeCells large h.dimension.val h.stages.val nodes).isSome then some (⟨h,nodes⟩,rest) else none
      else none

def GoodImage {w : Nat} (large : 12<2^w) (i : Fin 10) (a : QueryImage w) : Prop :=
  HeaderOK large i a.hdr ∧ a.cells.length=(a.hdr.stages.val+2)*(a.hdr.dimension.val*a.hdr.dimension.val) ∧
  (decodeCells large a.hdr.dimension.val a.hdr.stages.val a.cells).isSome=true

theorem query_roundtrip {w : Nat} (large : 12<2^w) (i : Fin 10) (a : QueryImage w) (tail : List Bool)
    (good : GoodImage large i a) :
    takeQuery large i (wordStream (queryWords a)++tail)=some (a,tail) := by
  obtain ⟨head,ln,cells⟩ := good
  rw [queryWords,word_stream_append,List.append_assoc]
  have h := take_words_append (headerFields a.hdr) (wordStream (a.cells.flatMap slotFields)++tail)
  rw [header_fields_length] at h
  have r := take_slots_roundtrip a.cells tail
  rw [ln] at r
  simp only [takeQuery,h,header_fields_roundtrip,if_pos head,r,cells,if_true]

def takeQueries {w : Nat} (large : 12<2^w) : List (Fin 10) → List Bool → Option (List (QueryImage w) × List Bool)
  | [],bs => some ([],bs)
  | i::ids,bs =>
    match takeQuery large i bs with
    | none => none
    | some (p,tail) => (takeQueries large ids tail).map (fun (ps,rest) => (p::ps,rest))

theorem queries_roundtrip {w : Nat} (large : 12<2^w) (ids : List (Fin 10)) (f : Fin 10 → QueryImage w)
    (tail : List Bool) (good : ∀ i∈ids,GoodImage large i (f i)) :
    takeQueries large ids (wordStream ((ids.map f).flatMap queryWords)++tail)=some (ids.map f,tail) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp only [List.map_cons,List.flatMap_cons,word_stream_append,List.append_assoc,takeQueries]
    have h := query_roundtrip large i (f i) (wordStream ((ids.map f).flatMap queryWords)++tail) (good i (by simp))
    rw [h]
    dsimp only
    rw [ih (fun j h => good j (by simp [h]))]
    rfl

def OutputOK {w : Nat} (large : 12<2^w) (p : OutputPacket w) : Prop :=
  p.version.val=1 ∧ p.width.val=w ∧ p.queries.val=10 ∧
  p.markedLoId.val≤10 ∧ p.markedHiId.val≤10 ∧ p.quotaLoId.val≤10 ∧ p.quotaHiId.val≤10 ∧
  p.results.empty.val≤1 ∧
  (parseWeight large p.results.markedLo).isSome=true ∧ (parseWeight large p.results.markedHi).isSome=true ∧
  (parseWeight large p.results.quotaLo).isSome=true ∧ (parseWeight large p.results.quotaHi).isSome=true

instance {w : Nat} (large : 12<2^w) (p : OutputPacket w) : Decidable (OutputOK large p) := by
  unfold OutputOK
  infer_instance

def parse {w : Nat} (large : 12<2^w) (bs : List Bool) : Option (CertificateImage w) :=
  match takeWords w 16 bs with
  | none => none
  | some (ws,tail) => match outputOfFields ws with
    | none => none
    | some out =>
      if OutputOK large out then
        match takeQueries large (List.finRange 10) tail with
        | some (xs,[]) => some ⟨out,xs⟩
        | _ => none
      else none

theorem certificate_roundtrip {w : Nat} (large : 12<2^w) (out : OutputPacket w)
    (f : Fin 10 → QueryImage w) (go : OutputOK large out) (gq : ∀ i,GoodImage large i (f i)) :
    parse large (serialize ⟨out,(List.finRange 10).map f⟩)=some ⟨out,(List.finRange 10).map f⟩ := by
  let qs := (List.finRange 10).map f
  let tail := wordStream (qs.flatMap queryWords)
  have front := take_words_append (outputFields out) tail
  rw [output_fields_length] at front
  have body := queries_roundtrip large (List.finRange 10) f [] (fun i _ => gq i)
  rw [List.append_nil] at body
  change parse large (wordStream (outputFields out++qs.flatMap queryWords))=_
  rw [word_stream_append]
  change parse large (wordStream (outputFields out)++tail)=_
  rw [parse,front]
  dsimp only
  rw [output_fields_roundtrip]
  dsimp only
  rw [if_pos go]
  change (match takeQueries large (List.finRange 10) tail with
    | some (xs,[]) => some (CertificateImage.mk out xs)
    | _ => none)=_
  rw [body]

end Ohlc.WitnessCertificate
