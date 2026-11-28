import RecordStore.Headers
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

def ZeroWire {w : Nat} (p : Wire w) : Prop := p.tag.val=1 ∧ p.payload.val=0
def FiniteWire {w : Nat} (cap : Nat) (p : Wire w) : Prop := finitePair cap p.tag.val p.payload.val=true
def WaitingWire {w : Nat} (a : Word w) (p : Wire w) : Prop := a.val=0 ∧ ZeroWire p
def LiveWire {w : Nat} (cap : Nat) (a : Word w) (p : Wire w) : Prop :=
  WaitingWire a p ∨ (a.val=1 ∧ FiniteWire cap p)

def codeShape {w : Nat} (cap : Nat) (p : CodePacket w) : Prop :=
  (p.tag.val=0 ∧ LiveWire cap p.active p.peak ∧ ZeroWire p.finalPeak ∧ p.flag.val=0) ∨
  ((p.tag.val=1 ∨ p.tag.val=2) ∧ LiveWire cap p.active p.peak ∧ FiniteWire cap p.finalPeak ∧ p.flag.val=0) ∨
  ((p.tag.val=3 ∨ p.tag.val=4 ∨ p.tag.val=6) ∧ WaitingWire p.active p.peak ∧ FiniteWire cap p.finalPeak ∧ p.flag.val≤1) ∨
  (p.tag.val=5 ∧ WaitingWire p.active p.peak ∧ ZeroWire p.finalPeak ∧ p.flag.val=0) ∨
  (p.tag.val=7 ∧ p.index.val=0 ∧ LiveWire cap p.active p.peak ∧ ZeroWire p.finalPeak ∧ p.flag.val=0) ∨
  (p.tag.val=8 ∧ p.index.val≤2 ∧ WaitingWire p.active p.peak ∧ ZeroWire p.finalPeak ∧ p.flag.val=0)

theorem finite_witness {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w) (p : Wire w)
    (ok : FiniteWire cap p) : ∃ z : Int, ∃ fit : Fits w (.finite z),
    p=encodeWeight w (by omega) (.finite z) fit := by
  unfold FiniteWire at ok
  rw [finite_pair_exact large cap eq] at ok
  rw [gain_bound_exact] at ok
  cases h : parseGain large p with
  | none => rw [h] at ok; cases ok
  | some z =>
    obtain ⟨fit,wire⟩ := parse_gain_canonical large p z h
    exact ⟨z,fit,wire⟩

theorem finite_encoded {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (z : Int) (fit : Fits w (.finite z)) : FiniteWire cap (encodeWeight w (by omega) (.finite z) fit) := by
  unfold FiniteWire
  rw [finite_pair_exact large cap eq,gain_bound_exact,parse_gain_exact]
  rfl

theorem zero_witness {w : Nat} (large : 12<2^w) (p : Wire w) (z : ZeroWire p) :
    p=encodeWeight w (by omega) (.finite 0) (by change 0<2^w; omega) := by
  rcases p with ⟨tag,payload⟩
  exact (Wire.mk.injEq ..).mpr ⟨Fin.ext z.1,Fin.ext z.2⟩

def liveNumber : Live → Nat | .waiting=>0 | .active _=>1

theorem waiting_witness {w : Nat} (large : 12<2^w) (a : Word w) (p : Wire w) (z : WaitingWire a p) :
    ∃ fit : Fits w (.finite (livePeak Live.waiting)),
      a.val=liveNumber .waiting ∧ p=encodeWeight w (by omega) (.finite (livePeak .waiting)) fit := by
  exact ⟨by change 0<2^w;omega,z.1,zero_witness large p z.2⟩

theorem live_witness {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (a : Word w) (p : Wire w) (z : LiveWire cap a p) :
    ∃ l : Live, ∃ fit : Fits w (.finite (livePeak l)),
      a.val=liveNumber l ∧ p=encodeWeight w (by omega) (.finite (livePeak l)) fit := by
  rcases z with z | ⟨on,peak⟩
  · obtain ⟨f,v,s⟩ := waiting_witness large a p z
    exact ⟨.waiting,f,v,s⟩
  · obtain ⟨v,f,s⟩ := finite_witness large cap eq p peak
    exact ⟨.active v,f,on,s⟩

theorem encode_agrees {w : Nat} (large : 12<2^w) (p : CodePacket w) (c : Code)
    (i : codeIndex c<2^w) (h : Fits w (.finite (livePeak (codeLive c)))) (z : Fits w (.finite (codeValue c)))
    (tag : p.tag.val=codeTag c) (idx : p.index.val=codeIndex c)
    (a : p.active.val=liveNumber (codeLive c))
    (peak : p.peak=encodeWeight w (by omega) (.finite (livePeak (codeLive c))) h)
    (val : p.finalPeak=encodeWeight w (by omega) (.finite (codeValue c)) z)
    (flag : p.flag.val=(if codeFlag c then 1 else 0)) :
    p=encodeCode large c ⟨i,h,z⟩ := by
  cases p
  exact (CodePacket.mk.injEq ..).mpr
    ⟨Fin.ext tag,Fin.ext idx,Fin.ext a,peak,val,Fin.ext flag⟩

theorem terminal_witness (n : Nat) (h : n≤2) : terminalNumber (numberTerminal n)=n := by
  unfold numberTerminal
  split
  · change 0=n; omega
  · split
    · change 1=n; omega
    · change 2=n; omega

theorem flag_witness (n : Nat) (h : n≤1) : (if n==1 then 1 else 0)=n := by
  by_cases e : n=1 <;> simp [e] <;> omega

theorem code_shape_sound {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (p : CodePacket w) (shape : codeShape cap p) : (parseCode large p).isSome=true := by
  have zero : Fits w (.finite 0) := by change 0<2^w;omega
  have done (c : Code) (fit : CodeFits w c) (h : p=encodeCode large c fit) : (parseCode large p).isSome=true := by
    rw [h,parse_code_exact]; rfl
  rcases shape with ⟨tag,l,z,f⟩ | ⟨tag,l,z,f⟩ | ⟨tag,l,z,f⟩ | ⟨tag,l,z,f⟩ |
    ⟨tag,idx,l,z,f⟩ | ⟨tag,idx,l,z,f⟩
  · obtain ⟨l,h,a,peak⟩ := live_witness large cap eq p.active p.peak l
    exact done (.noStop p.index.val l) _ (encode_agrees large p (.noStop p.index.val l)
      p.index.isLt h zero tag rfl a peak (zero_witness large p.finalPeak z) f)
  · obtain ⟨l,h,a,peak⟩ := live_witness large cap eq p.active p.peak l
    obtain ⟨z,g,val⟩ := finite_witness large cap eq p.finalPeak z
    rcases tag with tag | tag
    · exact done (.firstLoss p.index.val l z) _ (encode_agrees large p (.firstLoss p.index.val l z)
        p.index.isLt h g tag rfl a peak val f)
    · exact done (.firstDisable p.index.val l z) _ (encode_agrees large p (.firstDisable p.index.val l z)
        p.index.isLt h g tag rfl a peak val f)
  · obtain ⟨h,a,peak⟩ := waiting_witness large p.active p.peak l
    obtain ⟨z,g,val⟩ := finite_witness large cap eq p.finalPeak z
    have flag := (flag_witness p.flag.val f).symm
    rcases tag with tag | tag | tag
    · exact done (.repeatLoss p.index.val (p.flag.val==1) z) _
        (encode_agrees large p (.repeatLoss p.index.val (p.flag.val==1) z) p.index.isLt h g tag rfl a peak val flag)
    · exact done (.repeatDisable p.index.val (p.flag.val==1) z) _
        (encode_agrees large p (.repeatDisable p.index.val (p.flag.val==1) z) p.index.isLt h g tag rfl a peak val flag)
    · exact done (.finishActive p.index.val (p.flag.val==1) z) _
        (encode_agrees large p (.finishActive p.index.val (p.flag.val==1) z) p.index.isLt h g tag rfl a peak val flag)
  · obtain ⟨h,a,peak⟩ := waiting_witness large p.active p.peak l
    exact done (.finishWaiting p.index.val) _ (encode_agrees large p (.finishWaiting p.index.val)
      p.index.isLt h zero tag rfl a peak (zero_witness large p.finalPeak z) f)
  · obtain ⟨l,h,a,peak⟩ := live_witness large cap eq p.active p.peak l
    exact done (.marking l) _ (encode_agrees large p (.marking l)
      (by change 0<2^w;omega) h zero tag idx a peak (zero_witness large p.finalPeak z) f)
  · obtain ⟨h,a,peak⟩ := waiting_witness large p.active p.peak l
    let t := numberTerminal p.index.val
    have ti : terminalNumber t=p.index.val := terminal_witness p.index.val idx
    exact done (.padding t) _ (encode_agrees large p (.padding t)
      (by change terminalNumber t<2^w; rw [ti]; exact p.index.isLt) h zero tag ti.symm a peak
      (zero_witness large p.finalPeak z) f)

theorem encoded_live_scalar {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (a : Word w) (l : Live) (fit : Fits w (.finite (livePeak l))) (h : a.val=liveNumber l) :
    LiveWire cap a (encodeWeight w (by omega) (.finite (livePeak l)) fit) := by
  cases l with
  | waiting => exact Or.inl ⟨h,rfl,rfl⟩
  | active z => exact Or.inr ⟨h,finite_encoded large cap eq _ _⟩

theorem encoded_waiting_scalar {w : Nat} (large : 12<2^w) (a : Word w) (l : Live)
    (fit : Fits w (.finite (livePeak l))) (h : a.val=liveNumber l) (wait : l=.waiting) :
    WaitingWire a (encodeWeight w (by omega) (.finite (livePeak l)) fit) := by
  subst l
  exact ⟨h,rfl,rfl⟩

theorem code_shape_encoded {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (c : Code) (fit : CodeFits w c) : codeShape cap (encodeCode large c fit) := by
  have active : (encodeCode large c fit).active.val=liveNumber (codeLive c) := rfl
  have live : LiveWire cap (encodeCode large c fit).active (encodeCode large c fit).peak :=
    encoded_live_scalar large cap eq _ _ _ active
  have waiting (h : codeLive c=.waiting) : WaitingWire (encodeCode large c fit).active (encodeCode large c fit).peak :=
    encoded_waiting_scalar large _ _ _ active h
  have gain : FiniteWire cap (encodeCode large c fit).finalPeak := finite_encoded large cap eq _ _
  have flag : (encodeCode large c fit).flag.val≤1 := by
    change (if codeFlag c then 1 else 0)≤1
    split <;> decide
  cases c with
  | noStop i l =>
    exact Or.inl ⟨rfl,live,⟨rfl,rfl⟩,rfl⟩
  | firstLoss i l z =>
    exact Or.inr (Or.inl ⟨Or.inl rfl,live,gain,rfl⟩)
  | firstDisable i l z =>
    exact Or.inr (Or.inl ⟨Or.inr rfl,live,gain,rfl⟩)
  | repeatLoss i f z =>
    exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl,(waiting rfl),gain,flag⟩))
  | repeatDisable i f z =>
    exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inl rfl),(waiting rfl),gain,flag⟩))
  | finishWaiting i =>
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,(waiting rfl),⟨rfl,rfl⟩,rfl⟩)))
  | finishActive i f z =>
    exact Or.inr (Or.inr (Or.inl ⟨Or.inr (Or.inr rfl),(waiting rfl),gain,flag⟩))
  | marking l =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,live,⟨rfl,rfl⟩,rfl⟩))))
  | padding t =>
    have idx : terminalNumber t≤2 := by cases t <;> decide
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,idx,(waiting rfl),⟨rfl,rfl⟩,rfl⟩))))

theorem code_shape_exact {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w) (p : CodePacket w) :
    codeShape cap p ↔ (codeBound large cap eq p).isSome=true := by
  rw [code_bound_exact]
  constructor
  · exact code_shape_sound large cap eq p
  · intro h
    cases e : parseCode large p with
    | none => rw [e] at h; cases h
    | some c =>
      obtain ⟨fit,rep⟩ := parse_code_canonical large p c e
      rw [rep]
      exact code_shape_encoded large cap eq c fit

end Ohlc.RecordStore



