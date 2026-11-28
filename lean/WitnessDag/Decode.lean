import WitnessDag.Query
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace Ohlc.Witness
open Tropical Weighted

def expand {Key : Type} {n : Nat} (lookup : Key→Option (Node n Key)) : Nat→Key→Option (List Code)
 | fuel,key=>match lookup key with
   | none=>none
   | some node=>match node.instruction with
     | .empty=>some []
     | .edge e=>some [e]
     | .join l r=>match fuel with
       | 0=>none
       | k+1=>match expand lookup k l,expand lookup k r with
         | some a,some b=>some (a++b)
         | _,_=>none

theorem expansion_checked {Key : Type} (I : Instance) (c : Component) (pad neg : Bool)
 (priority : Key→Nat) (lookup : Key→Option (Node (Bridge.vertices I).length Key))
 (allGood : ∀key node,lookup key=some node → Good I c pad neg priority lookup key node)
 (fuel : Nat) (key : Key) (node : Node (Bridge.vertices I).length Key)
 (found : lookup key=some node) (enough : priority key≤fuel) :
 ∃es w,expand lookup fuel key=some es ∧
  Walk I (Bridge.Legal I c pad) (Bridge.decode I node.start) es (Bridge.decode I node.finish) node.count w ∧
  node.gain=Bridge.sign neg w := by
 induction fuel generalizing key node with
 | zero=>
  have good:=allGood key node found
  cases hi : node.instruction with
  | empty=>
   simp only [Good,hi] at good
   obtain ⟨same,count,gain⟩:=good
   refine ⟨[],0,by simp only [expand,found,hi],?_,?_⟩
   · rw [same,count];exact Walk.nil _
   · rw [gain,Bridge.sign_zero]
  | edge e=>
   simp only [Good,hi] at good
   refine ⟨[e],weight I e,by simp only [expand,found,hi],?_,good.2.2.2.2⟩
   have walk : Walk I (Bridge.Legal I c pad) (source I e) [e] (target I e) (resource e) (weight I e):=
    by simpa using Walk.cons good.1 (Walk.nil (target I e))
   rw [good.2.1,good.2.2.1,good.2.2.2.1] at walk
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
     have less : priority l<priority key:=good.1
     omega
 | succ fuel ih=>
  have good:=allGood key node found
  cases hi : node.instruction with
  | empty=>
   simp only [Good,hi] at good
   obtain ⟨same,count,gain⟩:=good
   refine ⟨[],0,by simp only [expand,found,hi],?_,?_⟩
   · rw [same,count];exact Walk.nil _
   · rw [gain,Bridge.sign_zero]
  | edge e=>
   simp only [Good,hi] at good
   refine ⟨[e],weight I e,by simp only [expand,found,hi],?_,good.2.2.2.2⟩
   have walk : Walk I (Bridge.Legal I c pad) (source I e) [e] (target I e) (resource e) (weight I e):=
    by simpa using Walk.cons good.1 (Walk.nil (target I e))
   rw [good.2.1,good.2.2.1,good.2.2.2.1] at walk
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
     obtain ⟨es,x,expA,walkA,gainA⟩:=ih l a ha (by omega)
     obtain ⟨fs,y,expB,walkB,gainB⟩:=ih r b hb (by omega)
     refine ⟨es++fs,x+y,by simp only [expand,found,hi,expA,expB],?_,?_⟩
     · rw [middle] at walkA
       have walk:=walk_append I (Bridge.Legal I c pad) walkA walkB
       rw [start,finish,←count] at walk
       exact walk
     · rw [gain,gainA,gainB,Bridge.sign_add]
end Ohlc.Witness
