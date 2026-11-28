import WitnessDag.ZeroChoice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace Ohlc.Witness
open Tropical Weighted

def edgeChoice (I : Instance) (c : Component) (pad neg : Bool) (r : Nat) (i j : Bridge.Index I) : Option (Code×Int):=
 select (Bridge.edgeValue I c pad neg r i j) (paddedCandidates I c)

theorem edge_choice_value (I : Instance) (c : Component) (pad neg : Bool) (r : Nat) (i j : Bridge.Index I) :
 pickWeight (edgeChoice I c pad neg r i j)=Bridge.adjacency I c pad neg r i j:=select_weight _ _

theorem edge_choice_finite (I : Instance) (c : Component) (pad neg : Bool) (r : Nat) (i j : Bridge.Index I) (w : Int) :
 Bridge.adjacency I c pad neg r i j=.finite w ↔ ∃e,edgeChoice I c pad neg r i j=some (e,w):=select_finite _ _ _

theorem edge_choice_legal (I : Instance) (c : Component) (pad neg : Bool) (r : Nat) (i j : Bridge.Index I)
 (e : Code) (w : Int) (selected : edgeChoice I c pad neg r i j=some (e,w)) :
 e∈paddedCandidates I c ∧ Bridge.Legal I c pad e ∧ source I e=Bridge.decode I i ∧ target I e=Bridge.decode I j ∧
 resource e=r ∧ w=Bridge.sign neg (weight I e) := by
 have mem:=select_member (Bridge.edgeValue I c pad neg r i j) (paddedCandidates I c) e w selected
 have val:=mem.2
 unfold Bridge.edgeValue at val
 split at val
 · rename_i good
   exact ⟨mem.1,good.1,good.2.1,good.2.2.1,good.2.2.2,by cases val;rfl⟩
 · contradiction

theorem edge_choice_walk (I : Instance) (c : Component) (pad neg : Bool) (r : Nat) (i j : Bridge.Index I)
 (e : Code) (w : Int) (selected : edgeChoice I c pad neg r i j=some (e,w)) :
 Bridge.Reach I c pad neg (Bridge.decode I i) (Bridge.decode I j) r w := by
 have good:=edge_choice_legal I c pad neg r i j e w selected
 exact Bridge.edge_relation_reach I c pad neg r ⟨e,good.2⟩
end Ohlc.Witness
