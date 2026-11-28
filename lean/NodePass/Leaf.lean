import NodePass.Keys
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.NodePass
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier Preparation EagerBit PrepareBit Arithmetic

/-- Compare the external code against the actual bounded list before
    evaluating any of its graph guards. -/
def memberWork {α : Type} [DecidableEq α] (F : Nat) (needle : α) : List α → BitWork Bool
  | [] => ⟨false,8*F⟩
  | a::as =>
    if needle=a then ⟨true,48*F⟩
    else let tail := memberWork F needle as
         ⟨tail.value,tail.bitOperations+48*F⟩

theorem member_work_iff {α : Type} [DecidableEq α] (F : Nat) (x : α) (xs : List α) :
    (memberWork F x xs).value=true ↔ x∈xs := by
  induction xs with
  | nil => simp [memberWork]
  | cons a as ih =>
    by_cases same : x=a
    · simp [memberWork,same]
    · simp [memberWork,same,ih]

theorem member_work_cost {α : Type} [DecidableEq α] (F : Nat) (x : α) (xs : List α) :
    (memberWork F x xs).bitOperations≤(48*xs.length+8)*F := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    simp only [memberWork,List.length_cons]
    split
    · exact Nat.mul_le_mul_right _ (by omega)
    · dsimp only
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at ih ⊢
      omega

def leafWork (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (w : Nat) (candidates : List Code) (vertices : List Vertex)
    (e : Code) (u v : Nat) (units : Nat) (gain : Int) : BitWork Bool :=
  let F := fee (parserWidth w)
  let mem := memberWork F e candidates
  if mem.value then
    let p := evaluateBits I C c pad e
    let a := listRead F vertices u
    let b := listRead F vertices v
    ⟨p.value.allowed && decide (a.value=some p.value.origin ∧ b.value=some p.value.destination ∧
      p.value.units=units ∧ gain=Bridge.sign neg p.value.gain),
      mem.bitOperations+p.bitOperations+a.bitOperations+b.bitOperations+160*F⟩
  else ⟨false,mem.bitOperations+16*F⟩

theorem leaf_work_iff (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (w : Nat) (vs : List Vertex)
    (e : Code) (u v units : Nat) (g : Int) :
    (leafWork I C c pad neg w (candidatesBits I C c).value vs e u v units g).value=true ↔
    Bridge.Legal I c pad e ∧ vs[u]?=some (source I e) ∧ vs[v]?=some (target I e) ∧
      resource e=units ∧ g=Bridge.sign neg (weight I e) := by
  let cs := (candidatesBits I C c).value
  let F := fee (parserWidth w)
  by_cases h : (memberWork F e cs).value=true
  · have mem : e∈(candidatesWork I C c).value := by
      rw [←candidates_bits_value]
      exact (member_work_iff F e cs).mp h
    have q := verified_eager_checker I b fit C c pad e mem
    obtain ⟨src,dst,un,gain⟩ := edge_fields I C c pad e
    have on : (memberWork (fee (parserWidth w)) e (candidatesBits I C c).value).value=true := h
    simp only [leafWork,if_pos on]
    simp only [Bool.and_eq_true,decide_eq_true_eq,list_read_value,q.1,src,dst,un,gain,edge_allowed]
  · have no : ¬Bridge.Legal I c pad e := by
      intro legal
      apply h
      apply (member_work_iff F e cs).mpr
      change e∈(candidatesBits I C c).value
      rw [candidates_bits_value,candidates_work_value,candidates_agree]
      exact Bridge.legal_finite I c pad e legal
    have off : ¬(memberWork (fee (parserWidth w)) e (candidatesBits I C c).value).value=true := h
    simp only [leafWork,if_neg off,Bool.false_eq_true,no,false_and]

theorem leaf_work_cost (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (w : Nat) (vs : List Vertex)
    (e : Code) (u v units : Nat) (g : Int) :
    let cs := (candidatesBits I C c).value
    (leafWork I C c pad neg w cs vs e u v units g).bitOperations≤
      (48*cs.length+24*vs.length+184)*fee (parserWidth w)+
        400000000*(N I+1)*(combinedWidth I b)^2 := by
  let cs := (candidatesBits I C c).value
  let F := fee (parserWidth w)
  have search := member_work_cost F e cs
  unfold leafWork
  dsimp only
  by_cases h : (memberWork F e cs).value=true
  · have mem : e∈(candidatesWork I C c).value := by
      rw [←candidates_bits_value]
      exact (member_work_iff F e cs).mp h
    have bits := (verified_eager_checker I b fit C c pad e mem).2.2.1
    have src := list_read_cost F vs u
    have dst := list_read_cost F vs v
    rw [if_pos h]
    change (memberWork F e cs).bitOperations+(evaluateBits I C c pad e).bitOperations+
      (listRead F vs u).bitOperations+(listRead F vs v).bitOperations+160*F≤_
    change _≤(48*cs.length+24*vs.length+184)*F+_
    simp only [Nat.add_mul,Nat.mul_assoc] at search src dst bits ⊢
    omega
  · rw [if_neg h]
    change (memberWork F e cs).bitOperations+16*F≤_
    change _≤(48*cs.length+24*vs.length+184)*F+_
    simp only [Nat.add_mul,Nat.mul_assoc] at search ⊢
    omega

end Ohlc.NodePass

