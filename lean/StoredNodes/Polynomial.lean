import StoredNodes.Composition
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys NodePass

theorem raise_pow {s j k : Nat} (hs : 1≤s) (h : j≤k) : s^j≤s^k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add]
  have x : 1≤s^l := Nat.one_le_pow _ _ hs
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (s^j) x

theorem extra_polynomial (A L w n p s : Nat) (hs : 1≤s)
    (a : A≤s) (ell : L≤s) (width : w+1≤s) (v : n≤s) (m : p≤s) :
    (400000000000000*A^4)*L^2+
      p*((24*w+10035+89*(1401*A^3)+46*n+242)*fee (parserWidth w)+
        32000000000000*A*L^2)+(242*p+453)*fee (parserWidth w)≤
      1000000000000000*s^6 := by
  have f := fee_bound w s width
  have p1 := raise_pow hs (show 1≤3 by decide)
  rw [Nat.pow_one] at p1
  have p36 := raise_pow hs (show 3≤6 by decide)
  have p46 := raise_pow hs (show 4≤6 by decide)
  have sz := Nat.pow_le_pow_left a 3
  have coeff : 24*w+10035+89*(1401*A^3)+46*n+242≤140000*s^3 := by omega
  have first : (400000000000000*A^4)*L^2≤400000000000000*s^6 := by
    simpa only [Nat.mul_assoc,←Nat.pow_add] using
      Nat.mul_le_mul (Nat.mul_le_mul_left 400000000000000 (Nat.pow_le_pow_left a 4)) (Nat.pow_le_pow_left ell 2)
  have edge : (24*w+10035+89*(1401*A^3)+46*n+242)*fee (parserWidth w)≤73400320000*s^5 := by
    refine Nat.le_trans (Nat.mul_le_mul coeff f) (Nat.le_of_eq ?_)
    rw [Nat.mul_mul_mul_comm,←Nat.pow_add]
  have lc : 32000000000000*A*L^2≤32000000000000*s^3 := by
    simpa only [Nat.mul_assoc,←Nat.pow_succ'] using
      Nat.mul_le_mul (Nat.mul_le_mul_left 32000000000000 a) (Nat.pow_le_pow_left ell 2)
  have repeated₁ : p*((24*w+10035+89*(1401*A^3)+46*n+242)*fee (parserWidth w))≤73400320000*s^6 := by
    have h := Nat.mul_le_mul m edge
    simpa only [Nat.mul_comm s (73400320000*s^5),Nat.mul_assoc,←Nat.pow_succ] using h
  have repeated₂ : p*(32000000000000*A*L^2)≤32000000000000*s^4 := by
    have h := Nat.mul_le_mul m lc
    simpa only [Nat.mul_comm s (32000000000000*s^3),Nat.mul_assoc,←Nat.pow_succ] using h
  have fixed : 242*p+453≤695*s := by omega
  have finish : (242*p+453)*fee (parserWidth w)≤364380160*s^3 := by
    refine Nat.le_trans (Nat.mul_le_mul fixed f) (Nat.le_of_eq ?_)
    rw [Nat.mul_mul_mul_comm,←Nat.pow_succ']
  rw [Nat.mul_add]
  omega

theorem complete_bound (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (rest : List (Word (globalWidth I b+1)))
    (parsed : takePackedQuery (widened_large (global_large I b)) id (x.words.toList.drop base)=some (a,rest))
    (shape : QueryShape I (widened_large (global_large I b)) id a)
    (cells : List (Cell (Bridge.vertices I).length))
    (decoded : decodeCells (widened_large (global_large I b)) (Bridge.vertices I).length a.hdr.stages.val a.cells=some cells) :
    let w := globalWidth I b+1
    let p := headerCount a.hdr
    let backed : base+15+22*p≤x.words.size := by
      change base+15+22*headerCount a.hdr≤x.words.size
      rw [←shape_header_count I _ id a shape]
      exact pool_backed x.words base _ id a rest parsed
    let space := pool_space x trusted base p backed
    let run := fromPhysical I b fit id x base a shape backed space
    run.bitOperations≤200000000000000000*(N I+1+w+x.words.size+1)^7 := by
  dsimp only
  let w := globalWidth I b+1
  let p := headerCount a.hdr
  let n := (Bridge.vertices I).length
  let s := N I+1+w+x.words.size+1
  have bound := (nodes_refine I b fit id x trusted base a rest parsed shape cells decoded).2.2.2
  have len : a.cells.length=p := shape_header_count I _ id a shape
  have pn : n≤p := by
    rw [←len]
    exact (shaped_stages_bound I (parsed_extent I _ id a shape)).2
  have pm : p≤x.words.size := by
    have physical := pool_backed x.words base (widened_large (global_large I b)) id a rest parsed
    rw [len] at physical
    omega
  have s1 : 1≤s := by dsimp [s]; omega
  have l := original_word_covers_front I b
  have extra : extraNodeBudget I b w n p≤1000000000000000*s^6 :=
    extra_polynomial (N I+1) (combinedWidth I b) w n p s s1 (by dsimp only [s];omega)
      (by dsimp only [s];omega) (by dsimp only [s];omega)
      (by dsimp only [s];omega) (by dsimp only [s];omega)
  have pow := raise_pow s1 (show 6≤7 by decide)
  change _≤200000000000000000*s^7
  change _≤100000000000000000*s^7+extraNodeBudget I b w n p at bound
  omega

end Ohlc.StoredNodes

