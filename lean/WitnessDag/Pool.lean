import WitnessDag.ZeroRoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace Ohlc.Witness
open Tropical Weighted Efficient

abbrev Ref (n : Nat) := Sum (ZeroKey n) (Nat×Fin n×Fin n)
abbrev Layer (n : Nat) := Vector (Vector (Option (Node n (Ref n))) n) n

def Instruction.mapRefs {α β : Type} (f : α→β) : Instruction α→Instruction β
 | .empty=>.empty
 | .edge e=>.edge e
 | .join l r=>.join (f l) (f r)
def Node.mapRefs {n : Nat} {α β : Type} (f : α→β) (v : Node n α) : Node n β:=
 ⟨v.start,v.finish,v.count,v.gain,v.instruction.mapRefs f⟩

structure Pool (n : Nat) where
 zero : ZeroTable n
 layers : List (Layer n)

def Pool.lookup {n : Nat} (pool : Pool n) : Ref n→Option (Node n (Ref n))
 | .inl key=>(pool.zero.lookup key).map (Node.mapRefs Sum.inl)
 | .inr (s,i,j)=>(pool.layers[s]?).bind (fun layer=>layer[i][j])

def refPriority (I : Instance) : Ref (Bridge.vertices I).length→Nat
 | .inl key=>keyPriority (zeroRank I) key
 | .inr (s,_,_)=>2*N I+3+s

def Pool.extend {n : Nat} (pool : Pool n) (layer : Layer n) : Pool n:=⟨pool.zero,pool.layers++[layer]⟩

theorem lookup_old_stage {n : Nat} (pool : Pool n) (layer : Layer n) (s : Nat) (i j : Fin n)
 (old : s<pool.layers.length) :
 (pool.extend layer).lookup (.inr (s,i,j))=pool.lookup (.inr (s,i,j)) := by
 simp only [Pool.lookup,Pool.extend,List.getElem?_append_left old]

theorem lookup_new_stage {n : Nat} (pool : Pool n) (layer : Layer n) (i j : Fin n) :
 (pool.extend layer).lookup (.inr (pool.layers.length,i,j))=layer[i][j] := by
 simp [Pool.lookup,Pool.extend,List.getElem?_append_right]

theorem lookup_stage_bound {n : Nat} (pool : Pool n) (s : Nat) (i j : Fin n) (node : Node n (Ref n))
 (found : pool.lookup (.inr (s,i,j))=some node) : s<pool.layers.length := by
 unfold Pool.lookup at found
 cases h : pool.layers[s]? with
 | none=>simp [h] at found
 | some a=>exact (List.getElem?_eq_some_iff.mp h).choose

theorem pool_frame {n : Nat} (pool : Pool n) (layer : Layer n) (key : Ref n) (node : Node n (Ref n))
 (found : pool.lookup key=some node) : (pool.extend layer).lookup key=some node := by
 cases key with
 | inl key=>exact found
 | inr key=>
  rcases key with ⟨s,i,j⟩
  rw [lookup_old_stage pool layer s i j (lookup_stage_bound pool s i j node found)]
  exact found

theorem good_frame {Key : Type} (I : Instance) (c : Component) (pad neg : Bool) (priority : Key→Nat)
 (old fresh : Key→Option (Node (Bridge.vertices I).length Key))
 (frame : ∀key node,old key=some node → fresh key=some node)
 (key : Key) (node : Node (Bridge.vertices I).length Key)
 (good : Good I c pad neg priority old key node) : Good I c pad neg priority fresh key node := by
 cases hi : node.instruction with
 | empty=>simpa only [Good,hi] using good
 | edge e=>simpa only [Good,hi] using good
 | join l r=>
  simp only [Good,hi] at good ⊢
  cases ha : old l with
  | none=>simp [ha] at good
  | some a=>
   cases hb : old r with
   | none=>simp [ha,hb] at good
   | some b=>
    rw [ha,hb] at good
    rw [frame l a ha,frame r b hb]
    exact good

def Pool.Good (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length) : Prop:=
 ∀key node,pool.lookup key=some node → Witness.Good I c pad neg (refPriority I) pool.lookup key node

theorem pool_extend_good (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length)
 (old : pool.Good I c pad neg) (layer : Layer (Bridge.vertices I).length)
 (new : ∀i j node,layer[i][j]=some node →
  Witness.Good I c pad neg (refPriority I) (pool.extend layer).lookup (.inr (pool.layers.length,i,j)) node) :
 (pool.extend layer).Good I c pad neg := by
 intro key node found
 cases key with
 | inl key=>
  exact good_frame I c pad neg _ _ _ (pool_frame pool layer) _ _ (old _ _ found)
 | inr key=>
  rcases key with ⟨s,i,j⟩
  by_cases h : s<pool.layers.length
  · have was:=found
    rw [lookup_old_stage pool layer s i j h] at was
    exact good_frame I c pad neg _ _ _ (pool_frame pool layer) _ _ (old _ _ was)
  · have bound:=lookup_stage_bound (pool.extend layer) s i j node found
    change s<(pool.layers++[layer]).length at bound
    simp only [List.length_append,List.length_singleton] at bound
    have eq : s=pool.layers.length:=by omega
    subst s
    rw [lookup_new_stage] at found
    exact new i j node found

theorem old_priority_less (I : Instance) (pool : Pool (Bridge.vertices I).length)
 (key : Ref (Bridge.vertices I).length) (node : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length))
 (found : pool.lookup key=some node) (i j : Bridge.Index I) :
 refPriority I key<refPriority I (.inr (pool.layers.length,i,j)) := by
 cases key with
 | inl key=>
  have rank : zeroRank I key.finish≤2*N I+1:=Bridge.index_rank_bound I key.finish
  simp only [refPriority,keyPriority]
  split <;> omega
 | inr key=>
  rcases key with ⟨s,a,b⟩
  have bound:=lookup_stage_bound pool s a b node found
  simp only [refPriority];omega

def initialPool (I : Instance) (c : Component) (pad neg : Bool) : Pool (Bridge.vertices I).length:=
 ⟨buildZero I c pad neg,[]⟩

theorem initial_pool_good (I : Instance) (c : Component) (pad neg : Bool) : (initialPool I c pad neg).Good I c pad neg := by
 intro key node found
 cases key with
 | inr key=>simp [initialPool,Pool.lookup] at found
 | inl key=>
  change ((buildZero I c pad neg).lookup key).map (Node.mapRefs Sum.inl)=some node at found
  cases hk : (buildZero I c pad neg).lookup key with
  | none=>simp [hk] at found
  | some v=>
   have eq : node=v.mapRefs Sum.inl:=by simpa only [hk,Option.map_some,Option.some.injEq] using found.symm
   subst node
   have valid:=zero_nodes_good I c pad neg key v hk
   cases hi : v.instruction with
   | empty=>simpa only [Witness.Good,Node.mapRefs,Instruction.mapRefs,hi] using valid
   | edge e=>simpa only [Witness.Good,Node.mapRefs,Instruction.mapRefs,hi] using valid
   | join l r=>
    simp only [Witness.Good,hi] at valid
    cases ha : (buildZero I c pad neg).lookup l with
    | none=>simp [ha] at valid
    | some a=>
     cases hb : (buildZero I c pad neg).lookup r with
     | none=>simp [ha,hb] at valid
     | some b=>
      simp only [Witness.Good,Node.mapRefs,Instruction.mapRefs,hi,Pool.lookup,initialPool,ha,hb,Option.map_some,refPriority]
      simpa only [ha,hb] using valid
end Ohlc.Witness
