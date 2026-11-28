import WitnessCertificate.PoolExact
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Bit Arena Weighted Tropical Witness WitnessSchedule WitnessConstruction WitnessFinish WitnessIntegration MatrixStore

def widen {q : Nat} (x : Word q) : Word (q+1) := ⟨x.val,wide_nat x⟩

def canonicalWire {q : Nat} (large : 12<2^q) (x : Wire q) : Wire (q+1) :=
  match eq : decodeWire x with
  | .infinity => infinityWire _
  | .finite z => encodeWeight (q+1) (by have h := widened_large large; omega) (.finite z) (finite_wire_width x z eq)

theorem canonical_wire_value {q : Nat} (large : 12<2^q) (x : Wire q) :
    decodeWire (canonicalWire large x)=decodeWire x := by
  unfold canonicalWire
  split
  · rename_i eq
    exact (decode_infinity _).trans eq.symm
  · rename_i z eq
    rw [decode_encode_weight,eq]

def parseWeight {w : Nat} (large : 12<2^w) (x : Wire w) : Option Weight :=
  if x=infinityWire w then some .infinity else (parseGain large x).map Weight.finite

theorem parse_canonical_wire {q : Nat} (large : 12<2^q) (x : Wire q) :
    parseWeight (widened_large large) (canonicalWire large x)=some (decodeWire x) := by
  unfold canonicalWire
  split
  · rename_i eq
    simp [parseWeight,eq]
  · rename_i z eq
    have f := finite_wire_width x z eq
    have ne : encodeWeight (q+1) (by have h := widened_large large; omega) (.finite z) f≠infinityWire (q+1) := by
      intro h
      have bad := congrArg decodeWire h
      rw [decode_encode_weight,decode_infinity] at bad
      cases bad
    simp [parseWeight,ne,parse_gain_exact,eq]

structure RootPacket (w : Nat) where
  present : Word w
  key : RefPacket w
  count : Word w
  gain : Wire w
  deriving DecidableEq

def blankRoot (w : Nat) : RootPacket w :=
  ⟨zeroWord w,blankRef w,zeroWord w,infinityWire w⟩

def hitRef {q : Nat} (large : 12<2^q) (h : Hit q) : RefPacket (q+1) :=
  let room := widened_large large
  match h.stage with
  | none => ⟨lit room 1 (by decide),zeroWord _,widen h.start,widen h.finish⟩
  | some k => ⟨lit room 2 (by decide),widen k,widen h.start,widen h.finish⟩

def hitPacket {q : Nat} (large : 12<2^q) : Option (Hit q) → RootPacket (q+1)
  | none => blankRoot _
  | some h => ⟨lit (widened_large large) 1 (by decide),hitRef large h,widen h.count,canonicalWire large h.score⟩

structure RootClaim (n : Nat) where
  root : Root n
  count : Nat
  deriving DecidableEq

def parseRoot {w : Nat} (large : 12<2^w) (n d : Nat) (p : RootPacket w) : Option (Option (RootClaim n)) :=
  if p.present.val=0 then
    if p=blankRoot w then some none else none
  else if p.present.val=1 then do
    let r ← decodeRef n d p.key
    let g ← parseGain large p.gain
    return some ⟨⟨r,g⟩,p.count.val⟩
  else none

theorem hit_ref_exact {q n : Nat} (large : 12<2^q) (h : Hit q) (i j : Fin n)
    (l : h.start.val=i.val) (r : h.finish.val=j.val) (d : Nat)
    (valid : InStages d (familyKey (h.stage.map Fin.val) i j)) :
    decodeRef n d (hitRef large h)=some (familyKey (h.stage.map Fin.val) i j) := by
  have ei := checked_index_value h.start.val i l
  have ej := checked_index_value h.finish.val j r
  cases s : h.stage with
  | none => simp [hitRef,s,decodeRef,lit,zeroWord,widen,ei,ej,familyKey,pathKey]
  | some k =>
    rw [s] at valid
    change k.val<d at valid
    simp [hitRef,s,decodeRef,lit,widen,ei,ej,familyKey,valid]

theorem canonical_gain_exact {q : Nat} (large : 12<2^q) (x : Wire q) (z : Int)
    (found : decodeWire x=.finite z) :
    parseGain (widened_large large) (canonicalWire large x)=some z := by
  unfold canonicalWire
  split
  · rename_i eq
    rw [found] at eq
    cases eq
  · rename_i v eq
    have same : v=z := Weight.finite.inj (eq.symm.trans found)
    subst v
    exact parse_gain_exact _ z _

theorem hit_packet_present {q n : Nat} (large : 12<2^q) (h : Hit q) (i j : Fin n)
    (l : h.start.val=i.val) (r : h.finish.val=j.val) (d : Nat)
    (valid : InStages d (familyKey (h.stage.map Fin.val) i j))
    (z : Int) (score : decodeWire h.score=.finite z) :
    parseRoot (widened_large large) n d (hitPacket large (some h))=
      some (some ⟨⟨familyKey (h.stage.map Fin.val) i j,z⟩,h.count.val⟩) := by
  have k := hit_ref_exact large h i j l r d valid
  simp [parseRoot,hitPacket,lit,widen,k,canonical_gain_exact large _ _ score]

theorem hit_packet_none {q : Nat} (large : 12<2^q) (n d : Nat) :
    parseRoot (widened_large large) n d (hitPacket large none)=some none := by
  simp [parseRoot,hitPacket,blankRoot,zeroWord]

def componentNumber : Component → Nat
  | .markedLive => 0 | .markedNonloss => 1 | .markedLoss => 2 | .quotaNonloss => 3 | .quotaLoss => 4

def bitWord {w : Nat} (large : 12<2^w) (b : Bool) : Word w :=
  lit large (if b then 1 else 0) (by cases b <;> decide)

structure QueryHeader (w : Nat) where
  id : Word w
  component : Word w
  negative : Word w
  padding : Word w
  dimension : Word w
  stages : Word w
  budget : Word w
  terminal : RootPacket w
  deriving DecidableEq

structure QueryImage (w : Nat) where
  hdr : QueryHeader w
  cells : List (SlotPacket w)

def headerAt {q : Nat} (large : 12<2^q) (id : Fin 10) (a : QueryPacket q) (nWord : Word q) : QueryHeader (q+1) :=
  let room := widened_large large
  let x := a.handles
  ⟨lit room id.val (by have h := id.isLt; omega),
   lit room (componentNumber (TenStore.componentAt id)) (by cases TenStore.componentAt id <;> decide),
   bitWord room (TenStore.signAt id),lit room 1 (by decide),
   widen nWord,widen x.current.dir.length,widen x.current.root.count,hitPacket large a.terminal⟩

def readQueryAt {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (id : Fin 10) (a : QueryPacket q) (nWord : Word q) : QueryImage (q+1) :=
  ⟨headerAt large id a nWord,collectPool H large sp dim a.handles⟩

def readQuery {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (id : Fin 10) (a : QueryPacket q)
    (eq : (loadPrepared H a.handles.zero.boundary sp).value.count.val=n) : QueryImage (q+1) :=
  let hdr := loadPrepared H a.handles.zero.boundary sp
  readQueryAt H large sp (n:=hdr.value.count.val) (eq.symm ▸ dim) id a hdr.value.count

theorem read_query_eq {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (id : Fin 10) (a : QueryPacket q)
    (eq : (loadPrepared H a.handles.zero.boundary sp).value.count.val=n) :
    readQuery H large sp dim id a eq=
      readQueryAt H large sp dim id a (loadPrepared H a.handles.zero.boundary sp).value.count := by
  subst n
  rfl

end Ohlc.WitnessCertificate
