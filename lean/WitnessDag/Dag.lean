import WitnessDag.GraphLeaves
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.Witness
open Tropical Weighted

inductive Instruction (Key : Type) where
 | empty
 | edge (code : Code)
 | join (left right : Key)
 deriving DecidableEq

structure Node (n : Nat) (Key : Type) where
 start : Fin n
 finish : Fin n
 count : Nat
 gain : Int
 instruction : Instruction Key
 deriving DecidableEq

def Good {Key : Type} (I : Instance) (c : Component) (pad neg : Bool)
 (priority : Key→Nat) (lookup : Key→Option (Node (Bridge.vertices I).length Key)) (key : Key)
 (node : Node (Bridge.vertices I).length Key) : Prop:=
 match node.instruction with
 | .empty=>node.start=node.finish ∧ node.count=0 ∧ node.gain=0
 | .edge e=>Bridge.Legal I c pad e ∧ source I e=Bridge.decode I node.start ∧ target I e=Bridge.decode I node.finish ∧
    resource e=node.count ∧ node.gain=Bridge.sign neg (weight I e)
 | .join l r=>match lookup l,lookup r with
   | some a,some b=>priority l<priority key ∧ priority r<priority key ∧
      a.start=node.start ∧ a.finish=b.start ∧ b.finish=node.finish ∧
      node.count=a.count+b.count ∧ node.gain=a.gain+b.gain
   | _,_=>False

instance goodDecidable {Key : Type} (I : Instance) (c : Component) (pad neg : Bool)
 (priority : Key→Nat) (lookup : Key→Option (Node (Bridge.vertices I).length Key)) (key : Key)
 (node : Node (Bridge.vertices I).length Key) : Decidable (Good I c pad neg priority lookup key node) := by
 cases hi : node.instruction with
 | empty=>unfold Good;rw [hi];infer_instance
 | edge e=>unfold Good;rw [hi];infer_instance
 | join l r=>
  simp only [Good,hi]
  cases lookup l <;> cases lookup r <;> dsimp only <;> infer_instance

def checkNode {Key : Type} (I : Instance) (c : Component) (pad neg : Bool)
 (priority : Key→Nat) (lookup : Key→Option (Node (Bridge.vertices I).length Key)) (key : Key)
 (node : Node (Bridge.vertices I).length Key) : Bool:=decide (Good I c pad neg priority lookup key node)

theorem check_node_iff {Key : Type} (I : Instance) (c : Component) (pad neg : Bool)
 (priority : Key→Nat) (lookup : Key→Option (Node (Bridge.vertices I).length Key)) (key : Key)
 (node : Node (Bridge.vertices I).length Key) :
 checkNode I c pad neg priority lookup key node=true ↔ Good I c pad neg priority lookup key node := by
 exact decide_eq_true_iff

/-- Local checks and strict dependency priorities reconstruct original legal walks.
 No matrix optimum or attaining physical path is a premise. -/
theorem checked_nodes_sound {Key : Type} (I : Instance) (c : Component) (pad neg : Bool)
 (priority : Key→Nat) (lookup : Key→Option (Node (Bridge.vertices I).length Key))
 (allGood : ∀k node,lookup k=some node → Good I c pad neg priority lookup k node)
 (key : Key) (node : Node (Bridge.vertices I).length Key) (found : lookup key=some node) :
 Bridge.Reach I c pad neg (Bridge.decode I node.start) (Bridge.decode I node.finish) node.count node.gain := by
 generalize hk : priority key=p
 induction p using Nat.strongRecOn generalizing key node with
 | ind p ih=>
  have good:=allGood key node found
  cases hi : node.instruction with
  | empty=>
   simp only [Good,hi] at good
   rcases good with ⟨same,zero,profit⟩
   rw [same,zero,profit]
   exact Bridge.reach_nil I c pad neg _
  | edge e=>
   simp only [Good,hi] at good
   have walk:=Bridge.reach_edge I c pad neg e good.1
   rw [good.2.1,good.2.2.1,good.2.2.2.1,←good.2.2.2.2] at walk
   exact walk
  | join l r=>
   simp only [Good,hi] at good
   cases ha : lookup l with
   | none=>simp [ha] at good
   | some a=>
    cases hb : lookup r with
    | none=>simp [ha,hb] at good
    | some b=>
     rw [ha,hb] at good
     obtain ⟨lessA,lessB,start,middle,finish,count,gain⟩:=good
     have left:=ih (priority l) (by omega) l a ha rfl
     have right:=ih (priority r) (by omega) r b hb rfl
     rw [middle] at left
     have both:=Bridge.reach_append I c pad neg left right
     rw [start,finish,←count,←gain] at both
     exact both
end Ohlc.Witness
