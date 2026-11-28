import WitnessDag.BaseLayers
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace Ohlc.Witness
open Tropical Weighted Efficient

def power {n : Nat} (pool : Pool n) (base : Roots n) (t : Nat) : State n:=
 if h : t=0 then installIdentity pool else
  let half:=power pool base (t/2)
  let square:=multiply half.pool half.roots half.roots
  if t%2=0 then square else multiply square.pool square.roots base
termination_by t
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem power_frame {n : Nat} (pool : Pool n) (base : Roots n) (t : Nat) (key : Ref n) (node : Node n (Ref n))
 (found : pool.lookup key=some node) : (power pool base t).pool.lookup key=some node := by
 induction t using Nat.strongRecOn with
 | ind t ih=>
  by_cases zero : t=0
  · subst t;rw [power,dif_pos rfl];exact pool_frame pool _ _ _ found
  · have half:=ih (t/2) (Nat.div_lt_self (by omega) (by decide))
    have square:=multiply_frame (power pool base (t/2)).pool (power pool base (t/2)).roots (power pool base (t/2)).roots key node half
    rw [power,dif_neg zero]
    dsimp only
    split
    · exact square
    · exact multiply_frame _ _ _ key node square

theorem power_roots_frame (I : Instance) (pool : Pool (Bridge.vertices I).length) (base old : Roots (Bridge.vertices I).length)
 (t : Nat) (valid : old.Valid I pool) : old.Valid I (power pool base t).pool := by
 intro i j r found
 obtain ⟨node,look,start,finish,count,gain⟩:=valid i j r found
 exact ⟨node,power_frame pool base t _ _ look,start,finish,count,gain⟩

theorem power_correct (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length)
 (base : Roots (Bridge.vertices I).length) (good : pool.Good I c pad neg) (valid : base.Valid I pool) (t : Nat) :
 (power pool base t).pool.Good I c pad neg ∧ (power pool base t).roots.Valid I (power pool base t).pool := by
 induction t using Nat.strongRecOn with
 | ind t ih=>
  by_cases zero : t=0
  · subst t;rw [power,dif_pos rfl];exact ⟨identity_install_good I c pad neg pool good,identity_install_valid I pool⟩
  · have half:=ih (t/2) (Nat.div_lt_self (by omega) (by decide))
    let h:=power pool base (t/2)
    let sq:=multiply h.pool h.roots h.roots
    have sqgood : sq.pool.Good I c pad neg:=multiply_good I c pad neg h.pool half.1 h.roots h.roots half.2 half.2
    have sqvalid : sq.roots.Valid I sq.pool:=multiply_valid I h.pool h.roots h.roots
    have bh : base.Valid I h.pool:=power_roots_frame I pool base base (t/2) valid
    have bsq : base.Valid I sq.pool:=multiply_roots_frame I h.pool h.roots h.roots base bh
    rw [power,dif_neg zero]
    dsimp only
    split
    · exact ⟨sqgood,sqvalid⟩
    · exact ⟨multiply_good I c pad neg sq.pool sqgood sq.roots base sqvalid bsq,multiply_valid I sq.pool sq.roots base⟩

theorem power_count {n : Nat} (pool : Pool n) (base : Roots n) (t : Nat) :
 (power pool base t).roots.count=t*base.count := by
 induction t using Nat.strongRecOn with
 | ind t ih=>
  by_cases zero : t=0
  · subst t;rw [power,dif_pos rfl];simp [installIdentity,install,freshRoots]
  · have half:=ih (t/2) (Nat.div_lt_self (by omega) (by decide))
    rw [power,dif_neg zero]
    dsimp only
    by_cases even : t%2=0
    · rw [if_pos even,multiply_count,half]
      have count : t=t/2+t/2:=by omega
      have h:=congrArg (fun q=>q*base.count) count
      simpa only [Nat.add_mul] using h.symm
    · rw [if_neg even,multiply_count,multiply_count,half]
      have count : t=t/2+t/2+1:=by omega
      have h:=congrArg (fun q=>q*base.count) count
      simpa only [Nat.add_mul,Nat.one_mul] using h.symm

theorem power_matrix {n : Nat} (pool : Pool n) (base : Roots n) (t : Nat) :
 (power pool base t).roots.matrix=(binaryPower base.matrix t).matrix := by
 induction t using Nat.strongRecOn with
 | ind t ih=>
  by_cases zero : t=0
  · subst t;rw [power,dif_pos rfl,binaryPower,dif_pos rfl];exact identity_install_matrix pool
  · have half:=ih (t/2) (Nat.div_lt_self (by omega) (by decide))
    rw [power,dif_neg zero,binaryPower,dif_neg zero]
    dsimp only
    by_cases even : t%2=0
    · simp only [if_pos even,multiply_matrix,half]
    · simp only [if_neg even,multiply_matrix,half]

theorem power_layer_bound {n : Nat} (pool : Pool n) (base : Roots n) (t : Nat) :
 (power pool base t).pool.layers.length≤pool.layers.length+2*binaryDepth t+1 := by
 induction t using Nat.strongRecOn with
 | ind t ih=>
  by_cases zero : t=0
  · subst t;rw [power,dif_pos rfl]
    simp [installIdentity,install,Pool.extend,binary_depth_zero]
  · have half:=ih (t/2) (Nat.div_lt_self (by omega) (by decide))
    rw [power,dif_neg zero,binary_depth_step t zero]
    dsimp only
    by_cases even : t%2=0
    · rw [if_pos even,multiply_layers];omega
    · rw [if_neg even,multiply_layers,multiply_layers];omega

theorem power_node_slots {n : Nat} (pool : Pool n) (base : Roots n) (t : Nat) :
 (power pool base t).pool.nodeSlots≤pool.nodeSlots+(2*binaryDepth t+1)*n*n := by
 have bound:=Nat.mul_le_mul_right n (Nat.mul_le_mul_right n (power_layer_bound pool base t))
 dsimp only [Pool.nodeSlots]
 simp only [Nat.add_mul] at bound ⊢
 omega
end Ohlc.Witness
