import CompleteVerifier.Metadata
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.CompleteVerifier
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical

def rootBound {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (n d : Nat) (p : RootPacket w) : Option (Option (RootClaim n)) :=
  if p.present.val=0 then
    if p=blankRoot w then some none else none
  else if p.present.val=1 then do
    let r ← decodeRef n d p.key
    let g ← gainBound large cap eq p.gain
    return some ⟨⟨r,g⟩,p.count.val⟩
  else none

theorem root_bound_exact {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (n d : Nat) (p : RootPacket w) :
    rootBound large cap eq n d p=parseRoot large n d p := by
  simp only [rootBound,parseRoot,gain_bound_exact]

def rootSemantic {n : Nat} (lookup : Ref n → Cell n) (i j : Fin n) (budget : Nat)
    (root : Option (Option (RootClaim n))) (raw : Weight) : Bool :=
  match root with
  | none => false
  | some none => decide (raw=.infinity)
  | some (some r) => checkFiniteRoot lookup i j budget r && decide (raw=.finite r.root.gain)

def rootStored {w q p : Nat} (P : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (large : 12<2^w) (n d : Nat) (data : Meta q) (packet : RootPacket w) (raw : Weight) : BitWork Bool :=
  let F := fee (parserWidth w)
  let cap := doubleWork (parserWidth w) w 1 0
  let parsed := rootBound large cap.value (by rw [double_value,Nat.one_mul]) n d packet
  let fixed := cap.bitOperations+512*F
  match parsed with
  | none => ⟨false,fixed⟩
  | some none => ⟨decide (raw=.infinity),fixed+16*F⟩
  | some (some r) =>
    let cell := poolLookup P ptr space large d r.root.reference
    let test := match cell.value.join with
      | none => false
      | some a => decide (a.start.val=data.start.val ∧ a.finish.val=data.finish.val ∧
          a.count=data.units.val ∧ a.count=r.count ∧ a.gain=r.root.gain)
    ⟨test && decide (raw=.finite r.root.gain),fixed+cell.bitOperations+128*F⟩

theorem root_stored_value {w q p n d : Nat} (P : Heap w) (ptr : Word w)
    (space : 22*p+2<2^w) (large : 12<2^w) (data : Meta q) (packet : RootPacket w)
    (raw : Weight) (lookup : Ref n → Cell n)
    (point : ∀ r,(poolLookup P ptr space large d r).value.join=lookup r)
    (i j : Fin n) (budget : Nat)
    (start : data.start.val=i.val) (finish : data.finish.val=j.val) (units : data.units.val=budget) :
    (rootStored P ptr space large n d data packet raw).value=
      rootSemantic lookup i j budget (parseRoot large n d packet) raw := by
  unfold rootStored
  dsimp only
  rw [root_bound_exact]
  cases parseRoot large n d packet with
  | none => rfl
  | some r =>
    cases r with
    | none => rfl
    | some r =>
      dsimp only [rootSemantic,checkFiniteRoot]
      rw [point]
      cases lookup r.root.reference with
      | none => rfl
      | some a => simp only [start,finish,units,Fin.ext_iff]

theorem root_stored_cost {w q p : Nat} (P : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (large : 12<2^w) (n d : Nat) (data : Meta q) (packet : RootPacket w) (raw : Weight) :
    (rootStored P ptr space large n d data packet raw).bitOperations≤(16*w+3898)*fee (parserWidth w) := by
  unfold rootStored
  dsimp only
  rw [double_cost,Nat.zero_add]
  split
  · simp only [Nat.add_mul,Nat.mul_assoc]; omega
  · simp only [Nat.add_mul,Nat.mul_assoc]; omega
  · rename_i r _
    have h := pool_lookup_cost P ptr space large d r.root.reference
    simp only [Nat.add_mul,Nat.mul_assoc] at h ⊢
    omega

theorem root_dimension_cast {w q p : Nat} (P : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (large : 12<2^w) (n m d : Nat) (e : n=m) (data : Meta q) (packet : RootPacket w) (raw : Weight) :
    rootStored P ptr space large n d data packet raw=rootStored P ptr space large m d data packet raw := by
  subst m
  rfl

end Ohlc.CompleteVerifier

