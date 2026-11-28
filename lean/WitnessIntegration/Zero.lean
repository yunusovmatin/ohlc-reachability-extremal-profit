import ProvenancePass
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Ohlc.WitnessIntegration
open Weighted Tropical Efficient Witness

structure Source (n : Nat) where
  zero : Dense n
  one : Dense n
  ranks : Vector Nat n
  pick : Bool → Fin n → Fin n → Option (Code × Int)
  start : Option (Fin n)
  finish : Option (Fin n)

structure Correct (I : Instance) (c : Component) (pad neg : Bool) (d : Source (Bridge.vertices I).length) : Prop where
  zero : d.zero = zeroA I c pad neg
  one : d.one = tabulate (Bridge.adjacency I c pad neg 1)
  ranks : (fun i : Bridge.Index I => d.ranks[i]) = zeroRank I
  weight : ∀ one i j, pickWeight (d.pick one i j) = Bridge.adjacency I c pad neg (ProvenancePass.units one) i j
  legal : ∀ one i j e w, d.pick one i j = some (e,w) →
    e∈paddedCandidates I c ∧ Bridge.Legal I c pad e ∧ source I e=Bridge.decode I i ∧
      target I e=Bridge.decode I j ∧ resource e=ProvenancePass.units one ∧ w=Bridge.sign neg (Weighted.weight I e)
  start : d.start = some (Bridge.sourceIndex I)
  finish : d.finish = some (Bridge.terminalIndex I c)

def zeroPaths {n : Nat} (d : Source n) : Vector (Vector (Option (Node n (ZeroKey n))) n) n :=
  let Z := closure d.zero (fun i => d.ranks[i])
  Vector.ofFn (fun i => Vector.ofFn (fun j => pathData d.zero Z i j))

def zeroTable {n : Nat} (d : Source n) : ZeroTable n :=
  ⟨Vector.ofFn (fun i => Vector.ofFn (fun j =>
    (d.pick false i j).map (fun (e,w) => ⟨i,j,0,w,.edge e⟩))),zeroPaths d⟩

theorem zero_paths_eq (I : Instance) (c : Component) (pad neg : Bool)
    (d : Source (Bridge.vertices I).length) (ok : Correct I c pad neg d) :
    (zeroTable d).paths=(buildZero I c pad neg).paths := by
  change zeroPaths d=_
  unfold zeroPaths buildZero
  rw [ok.zero,ok.ranks]

theorem zero_path_lookup (I : Instance) (c : Component) (pad neg : Bool)
    (d : Source (Bridge.vertices I).length) (ok : Correct I c pad neg d) (i j : Bridge.Index I) :
    (zeroTable d).lookup (pathKey i j)=(buildZero I c pad neg).lookup (pathKey i j) := by
  simp only [ZeroTable.lookup,pathKey,if_true,zero_paths_eq I c pad neg d ok]

theorem zero_edge_lookup {n : Nat} (d : Source n) (i j : Fin n) :
    (zeroTable d).lookup (edgeKey i j)=(d.pick false i j).map (fun (e,w) => ⟨i,j,0,w,.edge e⟩) := by
  simp [zeroTable,ZeroTable.lookup,edgeKey]

theorem zero_edge_finite (I : Instance) (c : Component) (pad neg : Bool)
    (d : Source (Bridge.vertices I).length) (ok : Correct I c pad neg d)
    (i j : Bridge.Index I) (w : Int) (finite : entries (zeroA I c pad neg) i j=.finite w) :
    AtWeight (zeroTable d) (edgeKey i j) w := by
  have eq := ok.weight false i j
  rw [zeroA,entries_tabulate] at finite
  change pickWeight (d.pick false i j)=Bridge.adjacency I c pad neg 0 i j at eq
  rw [finite] at eq
  cases selected : d.pick false i j with
  | none => simp [selected,pickWeight] at eq
  | some p =>
    obtain ⟨e,g⟩ := p
    simp only [selected,pickWeight,Weight.finite.injEq] at eq
    subst g
    exact ⟨⟨i,j,0,w,.edge e⟩,by rw [zero_edge_lookup,selected]; rfl,rfl,rfl,rfl,rfl⟩

theorem zero_path_finite (I : Instance) (c : Component) (pad neg : Bool)
    (d : Source (Bridge.vertices I).length) (ok : Correct I c pad neg d)
    (i j : Bridge.Index I) (w : Int) (finite : entries (zeroZ I c pad neg) i j=.finite w) :
    AtWeight (zeroTable d) (pathKey i j) w := by
  unfold AtWeight
  rw [zero_path_lookup I c pad neg d ok]
  exact path_at_weight I c pad neg i j w finite

theorem zero_good (I : Instance) (c : Component) (pad neg : Bool)
    (d : Source (Bridge.vertices I).length) (ok : Correct I c pad neg d)
    (key : ZeroKey (Bridge.vertices I).length) (node : Node (Bridge.vertices I).length (ZeroKey (Bridge.vertices I).length))
    (found : (zeroTable d).lookup key=some node) :
    Good I c pad neg (keyPriority (zeroRank I)) (zeroTable d).lookup key node := by
  cases key with
  | mk branch i j =>
    cases branch
    · change (zeroTable d).lookup (edgeKey i j)=some node at found
      rw [zero_edge_lookup] at found
      obtain ⟨⟨e,w⟩,picked,eq⟩ := Option.map_eq_some_iff.mp found
      subst node
      exact (ok.legal false i j e w picked).2
    · change (zeroTable d).lookup (pathKey i j)=some node at found
      rw [zero_path_lookup I c pad neg d ok,lookup_path] at found
      cases picked : zeroChoice (zeroA I c pad neg) (zeroZ I c pad neg) i j with
      | none => simp [pathData,picked] at found
      | some pair =>
        rcases pair with ⟨label,w⟩
        cases label with
        | none =>
          have eq : node=⟨i,j,0,w,.empty⟩ := by simpa only [pathData,picked,Option.some.injEq] using found.symm
          subst node
          obtain ⟨same,zero⟩ := zero_choice_empty (zeroA I c pad neg) (zeroZ I c pad neg) i j w picked
          exact ⟨same,rfl,zero⟩
        | some q =>
          have eq : node=⟨i,j,0,w,.join (pathKey i q) (edgeKey q j)⟩ := by simpa only [pathData,picked,Option.some.injEq] using found.symm
          subst node
          obtain ⟨x,y,pre,edge,total,less⟩ := zero_choice_pred (zeroA I c pad neg) (zeroZ I c pad neg)
            (zeroRank I) (actual_zero_ranked I c pad neg) i j q w picked
          obtain ⟨a,ha,astart,afinish,acount,again⟩ := zero_path_finite I c pad neg d ok i q x pre
          obtain ⟨b,hb,bstart,bfinish,bcount,bgain⟩ := zero_edge_finite I c pad neg d ok q j y edge
          simp only [Good,ha,hb]
          exact ⟨by dsimp only [keyPriority,pathKey]; simp only [if_true]; omega,
            by dsimp only [keyPriority,edgeKey,pathKey]; simp only [Bool.false_eq_true,if_false,if_true]; omega,
            astart,afinish.trans bstart.symm,bfinish,by rw [acount,bcount],by rw [again,bgain];exact total⟩

def initial {n : Nat} (d : Source n) : Pool n := ⟨zeroTable d,[]⟩

theorem initial_good (I : Instance) (c : Component) (pad neg : Bool)
    (d : Source (Bridge.vertices I).length) (ok : Correct I c pad neg d) :
    (initial d).Good I c pad neg := by
  intro key node found
  cases key with
  | inr key => simp [initial,Pool.lookup] at found
  | inl key =>
    change ((zeroTable d).lookup key).map (Node.mapRefs Sum.inl)=some node at found
    obtain ⟨v,hk,eq⟩ := Option.map_eq_some_iff.mp found
    subst node
    have valid := zero_good I c pad neg d ok key v hk
    cases hi : v.instruction with
    | empty => simpa only [Witness.Good,Node.mapRefs,Instruction.mapRefs,hi] using valid
    | edge e => simpa only [Witness.Good,Node.mapRefs,Instruction.mapRefs,hi] using valid
    | join l r =>
      simp only [Witness.Good,hi] at valid
      cases ha : (zeroTable d).lookup l with
      | none => simp [ha] at valid
      | some a =>
        cases hb : (zeroTable d).lookup r with
        | none => simp [ha,hb] at valid
        | some b =>
          simp only [Witness.Good,Node.mapRefs,Instruction.mapRefs,hi,Pool.lookup,initial,ha,hb,Option.map_some,refPriority]
          simpa only [ha,hb] using valid

theorem zero_roots_eq (I : Instance) (c : Component) (pad neg : Bool)
    (d : Source (Bridge.vertices I).length) (ok : Correct I c pad neg d) :
    zeroRoots (zeroTable d)=zeroRoots (buildZero I c pad neg) := by
  unfold zeroRoots
  rw [zero_paths_eq I c pad neg d ok]

theorem initial_roots (I : Instance) (c : Component) (pad neg : Bool)
    (d : Source (Bridge.vertices I).length) (ok : Correct I c pad neg d) :
    (zeroRoots (zeroTable d)).Valid I (initial d) := by
  intro i j r found
  rw [zero_roots_cell,Option.map_eq_some_iff] at found
  obtain ⟨node,look,eq⟩ := found
  subst r
  have lookPath : (zeroTable d).lookup (pathKey i j)=some node := look
  rw [zero_path_lookup I c pad neg d ok,lookup_path] at lookPath
  have info := path_meta I c pad neg i j node lookPath
  refine ⟨node.mapRefs Sum.inl,?_,info.1,info.2.1,info.2.2.1,rfl⟩
  change ((zeroTable d).paths[i][j]).map (Node.mapRefs Sum.inl)=some _
  exact congrArg (Option.map (Node.mapRefs Sum.inl)) look

end Ohlc.WitnessIntegration
