import WitnessDag.Decode
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace Ohlc.Witness
open Tropical Weighted Efficient

theorem roots_finite {n : Nat} (roots : Roots n) (i j : Fin n) (w : Int) :
 entries roots.matrix i j=.finite w ↔ ∃r,roots.cells[i][j]=some r ∧ r.gain=w := by
 rw [Roots.matrix,entries_tabulate]
 cases found : roots.cells[i][j] with
 | none=>simp [rootWeight]
 | some r=>simp only [rootWeight,Weight.finite.injEq,Option.some.injEq];exact ⟨fun h=>⟨r,rfl,h⟩,fun ⟨_,eq,h⟩=>eq ▸ h⟩

theorem roots_infinite {n : Nat} (roots : Roots n) (i j : Fin n) :
 entries roots.matrix i j=.infinity ↔ roots.cells[i][j]=none := by
 rw [Roots.matrix,entries_tabulate]
 cases roots.cells[i][j] <;> simp [rootWeight]

theorem query_attaining_decode (I : Instance) (c : Component) (pad neg : Bool) (t : Nat)
 (i j : Bridge.Index I) (w : Int) (finite : entries (query I c pad neg t).roots.matrix i j=.finite w) :
 ∃r node es raw,(query I c pad neg t).roots.cells[i][j]=some r ∧
  (query I c pad neg t).pool.lookup r.reference=some node ∧ node.count=t ∧ node.gain=w ∧
  expand (query I c pad neg t).pool.lookup (refPriority I r.reference) r.reference=some es ∧
  Walk I (Bridge.Legal I c pad) (Bridge.decode I i) es (Bridge.decode I j) t raw ∧ w=Bridge.sign neg raw := by
 obtain ⟨r,chosen,gain⟩:=(roots_finite _ i j w).mp finite
 obtain ⟨node,found,start,finish,count,profit⟩:=(query_correct I c pad neg t).2 i j r chosen
 have decoded:=expansion_checked I c pad neg (refPriority I) (query I c pad neg t).pool.lookup
  (query_correct I c pad neg t).1 (refPriority I r.reference) r.reference node found (Nat.le_refl _)
 obtain ⟨es,raw,ex,walk,signed⟩:=decoded
 rw [start,finish,count,query_count] at walk
 have nc : node.count=t:=count.trans (query_count I c pad neg t)
 have ng : node.gain=w:=profit.trans gain
 exact ⟨r,node,es,raw,chosen,found,nc,ng,ex,walk,ng.symm.trans signed⟩

theorem query_quota_node_bound (I : Instance) (c : Component) (pad neg : Bool) (t : Nat) (small : t≤I.params.K) :
 (query I c pad neg t).pool.nodeSlots≤8*(Bridge.vertices I).length*(Bridge.vertices I).length*Total.ceilLog2 (I.params.K+1)+
  8*(Bridge.vertices I).length*(Bridge.vertices I).length := by
 have depth:=binary_depth_mono small
 rw [←Total.ceil_log2_quota I.params] at depth
 have coeff : 2*binaryDepth t+6≤8*Total.ceilLog2 (I.params.K+1)+8:=by omega
 have scaled:=Nat.mul_le_mul_right (Bridge.vertices I).length (Nat.mul_le_mul_right (Bridge.vertices I).length coeff)
 have bound:=Nat.le_trans (query_node_bound I c pad neg t) scaled
 have eq : (8*Total.ceilLog2 (I.params.K+1)+8)*(Bridge.vertices I).length*(Bridge.vertices I).length=
  8*(Bridge.vertices I).length*(Bridge.vertices I).length*Total.ceilLog2 (I.params.K+1)+8*(Bridge.vertices I).length*(Bridge.vertices I).length:=by
  rw [Nat.add_mul,Nat.add_mul];ac_rfl
 rw [eq] at bound;exact bound

def componentRaw (I : Instance) (c : Component) (neg : Bool) : Weight:=
 entries (query I c true neg (budget I.params c)).roots.matrix (Bridge.sourceIndex I) (Bridge.terminalIndex I c)
def componentValue (I : Instance) (c : Component) (neg : Bool) : Weight:=
 if neg then negate (componentRaw I c neg) else componentRaw I c neg

theorem component_reference (I : Instance) (c : Component) (neg : Bool) :
 componentValue I c neg=TenStore.componentValue I c neg := by
 have raw : Arithmetic.preparedScalar I c
  (Arithmetic.queryPreparation I (Preparation.buildCache I).value c true neg).value (budget I.params c)=componentRaw I c neg := by
  rw [Arithmetic.query_preparation_scalar,Preparation.scalar_agrees,Scatter.scalar_agrees]
  exact congrArg (fun f=>f (Bridge.sourceIndex I) (Bridge.terminalIndex I c)) (query_optimum I c true neg (budget I.params c)).symm
 rw [componentValue,←raw]
 exact TenStore.query_scalar_reference I c neg

theorem sign_injective (neg : Bool) (a b : Int) (eq : Bridge.sign neg a=Bridge.sign neg b) : a=b := by
 cases neg <;> simp only [Bridge.sign,Bool.false_eq_true,if_false,if_true] at eq <;> omega

theorem normalized_finite (neg : Bool) (w : Weight) (z : Int) :
 (if neg then negate w else w)=.finite z → w=.finite (Bridge.sign neg z) := by
 cases neg <;> cases w <;> simp only [Bool.false_eq_true,if_false,if_true,negate,Bridge.sign,Weight.finite.injEq]
 · intro h;contradiction
 · exact fun h=>h
 · intro h;contradiction
 · intro h;omega

theorem component_attaining_decode (I : Instance) (c : Component) (neg : Bool) (profit : Int)
 (finite : TenStore.componentValue I c neg=.finite profit) :
 ∃r node es,(query I c true neg (budget I.params c)).pool.lookup r=some node ∧
  node.count=budget I.params c ∧ node.gain=Bridge.sign neg profit ∧
  expand (query I c true neg (budget I.params c)).pool.lookup (refPriority I r) r=some es ∧
  PaddedWalk I c sourceVertex es (.terminal c.terminal) (budget I.params c) profit := by
 rw [←component_reference] at finite
 have raw:=normalized_finite neg (componentRaw I c neg) profit finite
 obtain ⟨r,node,es,w,_,found,count,gain,decoded,walk,signed⟩:=query_attaining_decode I c true neg (budget I.params c)
  (Bridge.sourceIndex I) (Bridge.terminalIndex I c) (Bridge.sign neg profit) raw
 have same : w=profit:=sign_injective neg w profit signed.symm
 subst w
 rw [Bridge.decode_source_index,Bridge.decode_terminal_index] at walk
 exact ⟨r.reference,node,es,found,count,gain,decoded,walk⟩
end Ohlc.Witness
