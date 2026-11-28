import NodePass.Compose
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.NodePass
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier Preparation GraphBit PrepareBit

def keyBudget (n d : Nat) : Nat :=
  500*(n+1)^2+(36*(n*n)+32*n+48)*d+12*d+200

theorem core_charge {n : Nat} (N w d : Nat) (rs : Vector Nat n) (cells : List (Cell n))
    (leaf : Code → Nat → Nat → Nat → Int → BitWork Bool) (B : Nat)
    (leafCost : ∀ e u v count gain,(leaf e u v count gain).bitOperations≤B) :
    (coreWork N w d rs cells leaf).bitOperations≤
      keyBudget n d*fee (parserWidth w)+
      ((d+2)*(n*n))*(B+(36*cells.length+680)*fee (parserWidth w))+24*fee (parserWidth w) := by
  let W := parserWidth w
  let F := fee W
  let ks := keysWork W rs d
  let check := fun key (v : Node n (Ref n)) =>
    localWork N w d rs cells (fun e x => leaf e x.start.val x.finish.val x.count x.gain) key v v.instruction
  have first : ks.bitOperations≤keyBudget n d*F := keys_work_charge W rs d
  have size : ks.value.length=(d+2)*(n*n) := by
    simp only [ks,keys_work_value,keys_for_length]
  have localBound (key) (v) : (check key v).bitOperations≤B+(24*cells.length+528)*F :=
    local_work_cost N w d rs cells _ B (by intro e x; exact leafCost e x.start.val x.finish.val x.count x.gain)
      key v v.instruction
  have body := walk_work_cost w d cells check _ localBound ks.value
  rw [size] at body
  have eq : (12*cells.length+136)*F+(B+(24*cells.length+528)*F)+16*F=
      B+(36*cells.length+680)*F := by
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  change (walkWork w d cells check ks.value).bitOperations≤
    ((d+2)*(n*n))*((12*cells.length+136)*F+(B+(24*cells.length+528)*F)+16*F)+8*F at body
  rw [eq] at body
  change ks.bitOperations+(walkWork w d cells check ks.value).bitOperations+16*F≤_
  change _≤keyBudget n d*F+((d+2)*(n*n))*(B+(36*cells.length+680)*F)+24*F
  omega

def passBudget (A L w n d m : Nat) : Nat :=
  let F := fee (parserWidth w)
  (8000000*A+20000000000*A^4+26400000*A^2+92160000000*A^3)*L^2+
    (32*n+56+keyBudget n d)*F+
    m*((48*(1401*A^3)+24*n+184+36*m+680)*F+400000000*A*L^2)

theorem front_nodes_cost (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w d : Nat) (cells : List (Cell (Bridge.vertices I).length))
    (shape : cells.length=(d+2)*((Bridge.vertices I).length*(Bridge.vertices I).length)) :
    (frontNodes I b c pad neg w d cells).bitOperations≤
      passBudget (N I+1) (combinedWidth I b) w (Bridge.vertices I).length d cells.length := by
  let A := N I+1
  let L := combinedWidth I b
  let F := fee (parserWidth w)
  let n := (Bridge.vertices I).length
  let m := cells.length
  let C := (cacheBits I).value
  let vs := indexedVertices I b C
  let rs := rankListBits I b C vs.value
  let cs := candidatesBits I C c
  let eq := congrArg List.length (indexed_vertices_agree I b C)
  let pack := cast (congrArg (Vector Nat) eq) (packRanks vs.value rs.value (rank_list_length I b C vs.value))
  let leaf := leafWork I C c pad neg w cs.value vs.value
  let B := (48*(1401*A^3)+24*n+184)*F+400000000*A*L^2
  have b₁ := cache_bit_polynomial I b fit
  have b₂ := indexed_vertices_polynomial I b fit C
  have b₃ := indexed_rank_list_polynomial I b fit C
  have b₄ := padded_generation_polynomial I b fit C c
  have len : vs.value.length=n := eq
  have count : cs.value.length ≤ 1401*A^3 := actual_candidate_count I C c
  have cb : ∀ e i j t g,(leaf e i j t g).bitOperations≤B := by
    intro e i j t g
    have h := leaf_work_cost I b fit C c pad neg w vs.value e i j t g
    change (leaf e i j t g).bitOperations≤
      (48*cs.value.length+24*vs.value.length+184)*F+400000000*A*L^2 at h
    rw [len] at h
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  have body := core_charge (N I) w d pack cells leaf B cb
  change (coreWork (N I) w d pack cells leaf).bitOperations≤
    keyBudget n d*F+((d+2)*(n*n))*(B+(36*m+680)*F)+24*F at body
  have mv : (d+2)*(n*n)=m := shape.symm
  rw [mv] at body
  have compose : B+(36*m+680)*F=
      (48*(1401*A^3)+24*n+184+36*m+680)*F+400000000*A*L^2 := by
    unfold B
    simp only [Nat.add_mul]
    omega
  rw [compose] at body
  unfold frontNodes
  dsimp only
  rw [core_cast eq]
  change (cacheBits I).bitOperations+vs.bitOperations+rs.bitOperations+cs.bitOperations+
    (32*vs.value.length+32)*F+(coreWork (N I) w d pack cells leaf).bitOperations≤_
  rw [len]
  change (cacheBits I).bitOperations≤8000000*A*L^2 at b₁
  change vs.bitOperations≤20000000000*A^4*L^2 at b₂
  change rs.bitOperations≤26400000*A^2*L^2 at b₃
  change cs.bitOperations≤92160000000*A^3*L^2 at b₄
  change _≤passBudget A L w n d m
  change _≤(8000000*A+20000000000*A^4+26400000*A^2+92160000000*A^3)*L^2+
    (32*n+56+keyBudget n d)*F+
    m*((48*(1401*A^3)+24*n+184+36*m+680)*F+400000000*A*L^2)
  simp only [Nat.add_mul,Nat.mul_assoc] at b₁ b₂ b₃ b₄ body ⊢
  omega

private theorem powBound {s i j : Nat} (hs : 1≤s) (h : i≤j) : s^i≤s^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add]
  have hk : 1≤s^k := Nat.one_le_pow _ _ hs
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (s^i) hk

theorem pass_budget_polynomial (A L w n d m s : Nat) (hs : 1≤s)
    (a : A≤s) (l : L≤s) (p : w≤s) (u : n≤s) (v : d≤s) (z : m≤s) :
    passBudget A L w n d m ≤ 1000000000000*s^6 := by
  have sq : s*s=s^2 := (Nat.pow_two s).symm
  have cube : s^2*s=s^3 := rfl
  have fourth : s^3*s=s^4 := rfl
  have p12 := powBound hs (show 1≤2 by decide)
  have p13 := powBound hs (show 1≤3 by decide)
  have p14 := powBound hs (show 1≤4 by decide)
  have p23 := powBound hs (show 2≤3 by decide)
  have p34 := powBound hs (show 3≤4 by decide)
  have p46 := powBound hs (show 4≤6 by decide)
  have p56 := powBound hs (show 5≤6 by decide)
  rw [Nat.pow_one] at p12 p13 p14
  have hA2 := Nat.pow_le_pow_left a 2
  have hA3 := Nat.pow_le_pow_left a 3
  have hA4 := Nat.pow_le_pow_left a 4
  have hL2 := Nat.pow_le_pow_left l 2
  have feeBase : 3*w+13≤16*s := by omega
  have f : fee (parserWidth w)≤524288*s^2 := by
    change 2048*(3*w+10+3)^2≤_
    calc
      2048*(3*w+10+3)^2 ≤ 2048*(16*s)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by rw [Nat.mul_pow, ←Nat.mul_assoc]
  have hN2 : n*n≤s^2 := sq ▸ Nat.mul_le_mul u u
  have n1 : n+1≤2*s := by omega
  have hn1 : (n+1)^2≤4*s^2 := by
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left n1 2
  have keyInner : 36*(n*n)+32*n+48≤116*s^2 := by omega
  have keyBody : (36*(n*n)+32*n+48)*d≤116*s^3 := by
    simpa only [Nat.mul_assoc,cube] using Nat.mul_le_mul keyInner v
  have keys : 32*n+56+keyBudget n d≤2500*s^3 := by
    unfold keyBudget
    clear keyInner
    omega
  have firstCoeff : 8000000*A+20000000000*A^4+26400000*A^2+92160000000*A^3 ≤ 113000000000*s^4 := by
    omega
  have first : (8000000*A+20000000000*A^4+26400000*A^2+92160000000*A^3)*L^2 ≤
      113000000000*s^6 := by
    simpa only [Nat.mul_assoc,←Nat.pow_add] using Nat.mul_le_mul firstCoeff hL2
  have keyTerm : (32*n+56+keyBudget n d)*fee (parserWidth w)≤1310720000*s^5 := by
    refine Nat.le_trans (Nat.mul_le_mul keys f) (Nat.le_of_eq ?_)
    rw [Nat.mul_mul_mul_comm,←Nat.pow_add]
  have coeff : 48*(1401*A^3)+24*n+184+36*m+680 ≤ 69000*s^3 := by omega
  have edge₁ : (48*(1401*A^3)+24*n+184+36*m+680)*fee (parserWidth w)≤36175872000*s^5 := by
    refine Nat.le_trans (Nat.mul_le_mul coeff f) (Nat.le_of_eq ?_)
    rw [Nat.mul_mul_mul_comm,←Nat.pow_add]
  have edge₂ : 400000000*A*L^2≤400000000*s^3 := by
    simpa only [Nat.mul_assoc,←Nat.pow_succ'] using Nat.mul_le_mul (Nat.mul_le_mul_left 400000000 a) hL2
  have p35 := powBound hs (show 3≤5 by decide)
  have edge : (48*(1401*A^3)+24*n+184+36*m+680)*fee (parserWidth w)+400000000*A*L^2≤
      36575872000*s^5 := by omega
  have loop : m*((48*(1401*A^3)+24*n+184+36*m+680)*fee (parserWidth w)+400000000*A*L^2)≤
      36575872000*s^6 := by
    have t := Nat.mul_le_mul z edge
    simpa only [Nat.mul_comm s (36575872000*s^5),Nat.mul_assoc,←Nat.pow_succ] using t
  unfold passBudget
  dsimp only
  omega

theorem front_nodes_polynomial (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w d : Nat) (cells : List (Cell (Bridge.vertices I).length))
    (shape : cells.length=(d+2)*((Bridge.vertices I).length*(Bridge.vertices I).length)) :
    (frontNodes I b c pad neg w d cells).bitOperations≤
      1000000000000*(N I+1+combinedWidth I b+w+cells.length+1)^6 := by
  obtain ⟨hd,hn⟩ := shaped_stages_bound I shape
  exact Nat.le_trans (front_nodes_cost I b fit c pad neg w d cells shape)
    (pass_budget_polynomial _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega))

end Ohlc.NodePass







