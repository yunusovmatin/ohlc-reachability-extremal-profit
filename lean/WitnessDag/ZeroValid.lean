import WitnessDag.ZeroTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace Ohlc.Witness
open Tropical Weighted Efficient

theorem zero_nodes_good (I : Instance) (c : Component) (pad neg : Bool) (key : ZeroKey (Bridge.vertices I).length)
 (node : Node (Bridge.vertices I).length (ZeroKey (Bridge.vertices I).length))
 (found : (buildZero I c pad neg).lookup key=some node) :
 Good I c pad neg (keyPriority (zeroRank I)) (buildZero I c pad neg).lookup key node := by
 cases key with
 | mk branch i j=>
  cases branch with
  | false=>
   change (buildZero I c pad neg).lookup (edgeKey i j)=some node at found
   rw [lookup_edge] at found
   cases picked : edgeChoice I c pad neg 0 i j with
   | none=>simp [atomData,picked] at found
   | some pair=>
    rcases pair with ⟨e,w⟩
    have eq : node=⟨i,j,0,w,.edge e⟩:=by simpa only [atomData,picked,Option.some.injEq] using found.symm
    subst node
    exact (edge_choice_legal I c pad neg 0 i j e w picked).2
  | true=>
   change (buildZero I c pad neg).lookup (pathKey i j)=some node at found
   rw [lookup_path] at found
   cases picked : zeroChoice (zeroA I c pad neg) (zeroZ I c pad neg) i j with
   | none=>simp [pathData,picked] at found
   | some pair=>
    rcases pair with ⟨label,w⟩
    cases label with
    | none=>
     have eq : node=⟨i,j,0,w,.empty⟩:=by simpa only [pathData,picked,Option.some.injEq] using found.symm
     subst node
     obtain ⟨same,zero⟩:=zero_choice_empty (zeroA I c pad neg) (zeroZ I c pad neg) i j w picked
     exact ⟨same,rfl,zero⟩
    | some q=>
     have eq : node=⟨i,j,0,w,.join (pathKey i q) (edgeKey q j)⟩:=by simpa only [pathData,picked,Option.some.injEq] using found.symm
     subst node
     obtain ⟨x,y,pre,edge,total,less⟩:=zero_choice_pred (zeroA I c pad neg) (zeroZ I c pad neg)
      (zeroRank I) (actual_zero_ranked I c pad neg) i j q w picked
     obtain ⟨a,ha,astart,afinish,acount,again⟩:=path_at_weight I c pad neg i q x pre
     obtain ⟨b,hb,bstart,bfinish,bcount,bgain⟩:=edge_at_weight I c pad neg q j y edge
     simp only [Good,ha,hb]
     exact ⟨by dsimp only [keyPriority,pathKey];simp only [if_true];omega,
      by dsimp only [keyPriority,edgeKey,pathKey];simp only [Bool.false_eq_true,if_false,if_true];omega,
      astart,afinish.trans bstart.symm,bfinish,by rw [acount,bcount],by rw [again,bgain];exact total⟩

theorem zero_nodes_checked (I : Instance) (c : Component) (pad neg : Bool) (key : ZeroKey (Bridge.vertices I).length)
 (node : Node (Bridge.vertices I).length (ZeroKey (Bridge.vertices I).length))
 (found : (buildZero I c pad neg).lookup key=some node) :
 checkNode I c pad neg (keyPriority (zeroRank I)) (buildZero I c pad neg).lookup key node=true :=
 (check_node_iff I c pad neg _ _ _ _).mpr (zero_nodes_good I c pad neg key node found)

theorem zero_nodes_graph_walk (I : Instance) (c : Component) (pad neg : Bool) (key : ZeroKey (Bridge.vertices I).length)
 (node : Node (Bridge.vertices I).length (ZeroKey (Bridge.vertices I).length))
 (found : (buildZero I c pad neg).lookup key=some node) :
 Bridge.Reach I c pad neg (Bridge.decode I node.start) (Bridge.decode I node.finish) node.count node.gain :=
 checked_nodes_sound I c pad neg _ _ (zero_nodes_good I c pad neg) key node found

theorem finite_zero_graph_witness (I : Instance) (c : Component) (pad neg : Bool) (i j : Bridge.Index I) (w : Int)
 (finite : entries (zeroZ I c pad neg) i j=.finite w) :
 ∃node,(buildZero I c pad neg).lookup (pathKey i j)=some node ∧ node.count=0 ∧ node.gain=w ∧
  Bridge.Reach I c pad neg (Bridge.decode I i) (Bridge.decode I j) 0 w := by
 obtain ⟨node,found,start,finish,count,gain⟩:=path_at_weight I c pad neg i j w finite
 have walk:=zero_nodes_graph_walk I c pad neg (pathKey i j) node found
 change node.start=i at start;change node.finish=j at finish
 rw [start,finish,count,gain] at walk
 exact ⟨node,found,count,gain,walk⟩
end Ohlc.Witness
