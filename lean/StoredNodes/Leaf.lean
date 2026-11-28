import StoredNodes.Candidate
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier Preparation CandidateArena StoredPreparation CanonicalArena Arithmetic
attribute [local irreducible] Bridge.vertices StoredPreparation.checked

def storedLeaf (I : Instance) (b width : Nat) (H : Heap (globalWidth I b))
    (header ptr : Word (globalWidth I b)) (m : Nat) (c : Component) (pad neg : Bool)
    (ready : HeaderReady I b H header) (e : Code) (u v count : Nat) (gain : Int) : BitWork Bool :=
  let found := seekCode H (global_large I b) width e m ptr 0
  match found.value with
  | none => ⟨false,found.bitOperations+16*fee width⟩
  | some hit =>
    let edge := checked I b H header hit c pad ready
    let h := getIndices H (global_large I b) header
    let x := StoredPreparation.vertexAt H (global_large I b) h.value.vertices u
    let y := StoredPreparation.vertexAt H (global_large I b) h.value.vertices v
    ⟨edge.value.1.allowed && decide (x.value=edge.value.1.origin ∧ y.value=edge.value.1.destination ∧
      edge.value.1.units=count ∧ gain=Bridge.sign neg edge.value.1.gain),
      found.bitOperations+edge.bitOperations+h.bitOperations+x.bitOperations+y.bitOperations+128*fee width⟩

theorem legal_generated (I : Instance) (c : Component) (pad : Bool) (e : Code)
    (legal : Bridge.Legal I c pad e) : e∈reference I c := by
  rw [reference_bits I (buildCache I).value c,PrepareBit.candidates_bits_value,
    candidates_work_value,candidates_agree]
  exact Bridge.legal_finite I c pad e legal

theorem stored_leaf_value (I : Instance) (b width : Nat) (H : Heap (globalWidth I b))
    (header ptr : Word (globalWidth I b)) (m : Nat) (c : Component) (pad neg : Bool)
    (ready : HeaderReady I b H header)
    (rep : CodesRep H (global_large I b) ptr (reference I c)) (len : m=(reference I c).length)
    (e : Code) (u v : Bridge.Index I) (count : Nat) (gain : Int) :
    (storedLeaf I b width H header ptr m c pad neg ready e u.val v.val count gain).value=true ↔
      Bridge.Legal I c pad e ∧ Bridge.decode I u=source I e ∧ Bridge.decode I v=target I e ∧
      resource e=count ∧ gain=Bridge.sign neg (weight I e) := by
  subst m
  unfold storedLeaf
  dsimp only
  have seek := seek_code_value H (global_large I b) width e (reference I c) ptr rep 0
  cases found : (seekCode H (global_large I b) width e (reference I c).length ptr 0).value with
  | none =>
    have no := seek.1.mp found
    have illegal : ¬Bridge.Legal I c pad e := fun h => no (legal_generated I c pad e h)
    simp only [illegal,Bool.false_eq_true,false_and]
  | some hit =>
    obtain ⟨_,tail,atHit⟩ := seek.2 hit found
    have edge := (checked_value I b H header hit c pad ready e tail atHit).1
    have props := header_specs I b H header ready
    have eu := vertex_at_value H (global_large I b) (Bridge.vertices I) _ props.2.2 u.val u.isLt
    have ev := vertex_at_value H (global_large I b) (Bridge.vertices I) _ props.2.2 v.val v.isLt
    change (StoredPreparation.vertexAt H (global_large I b) _ u.val).value=Bridge.decode I u at eu
    change (StoredPreparation.vertexAt H (global_large I b) _ v.val).value=Bridge.decode I v at ev
    obtain ⟨a,z,r,g⟩ := edge_fields I (buildCache I).value c pad e
    simp only [edge,eu,ev,Bool.and_eq_true,decide_eq_true_eq,EagerBit.evaluate_bits_value,edge_allowed,a,z,r,g]

theorem stored_leaf_cost (I : Instance) (b width : Nat) (fit : InputFits I b)
    (scale : fee (globalWidth I b)≤fee width) (H : Heap (globalWidth I b))
    (header ptr : Word (globalWidth I b)) (m : Nat) (c : Component) (pad neg : Bool)
    (ready : HeaderReady I b H header)
    (rep : CodesRep H (global_large I b) ptr (reference I c)) (len : m=(reference I c).length)
    (e : Code) (u v : Bridge.Index I) (count : Nat) (gain : Int) :
    (storedLeaf I b width H header ptr m c pad neg ready e u.val v.val count gain).bitOperations≤
      (89*m+46*(Bridge.vertices I).length+242)*fee width+
        32000000000000*(N I+1)*(combinedWidth I b)^2 := by
  subst m
  unfold storedLeaf
  dsimp only
  let f := fee width
  change fee (globalWidth I b)≤f at scale
  let n := (Bridge.vertices I).length
  let m := (reference I c).length
  let r := seekCode H (global_large I b) width e m ptr 0
  have find := seek_code_charge H (global_large I b) width scale e m ptr 0
  simp only [Nat.zero_add] at find
  have seek := seek_code_value H (global_large I b) width e (reference I c) ptr rep 0
  cases found : r.value with
  | none =>
    change r.bitOperations+16*f≤(89*m+46*n+242)*f+_
    change r.bitOperations≤(89*m+8)*f at find
    simp only [Nat.add_mul] at find ⊢
    omega
  | some hit =>
    obtain ⟨mem,tail,atHit⟩ := seek.2 hit found
    let accept : Ready I b H header hit c := ⟨ready,e,tail,atHit,mem⟩
    have ec := checked_cost I b fit H header hit c pad accept
    dsimp only
    rw [get_indices_cost,vertex_at_cost,vertex_at_cost]
    have a := Nat.mul_le_mul_left (23*u.val+25) scale
    have z := Nat.mul_le_mul_left (23*v.val+25) scale
    have fixed := Nat.mul_le_mul_left 56 scale
    have uv : (23*u.val+25)+(23*v.val+25)≤46*n+50 := by
      have hu := u.isLt
      have hv := v.isLt
      change u.val<n at hu
      change v.val<n at hv
      omega
    have bd := Nat.mul_le_mul_right f uv
    change r.bitOperations≤(89*m+8)*f at find
    change r.bitOperations+(checked I b H header hit c pad ready).bitOperations+24*fee (globalWidth I b)+
      (23*u.val+25)*fee (globalWidth I b)+(23*v.val+25)*fee (globalWidth I b)+128*f≤
      (89*m+46*n+242)*f+_
    simp only [Nat.add_mul] at find bd a z ⊢
    omega

end Ohlc.StoredNodes

