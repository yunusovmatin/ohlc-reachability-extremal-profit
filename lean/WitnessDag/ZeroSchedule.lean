import WitnessDag.ZeroValid
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace Ohlc.Witness
open Tropical Weighted Efficient

theorem flat_length {α β : Type} (xs : List α) (f : α→List β) (m : Nat)
 (each : ∀x∈xs,(f x).length=m) : (xs.flatMap f).length=xs.length*m := by
 induction xs with
 | nil=>simp
 | cons x xs ih=>
  simp only [List.flatMap_cons,List.length_append,List.length_cons]
  rw [each x List.mem_cons_self,ih (fun y hy=>each y (List.mem_cons_of_mem x hy))]
  simp only [Nat.add_mul,Nat.one_mul]
  omega

theorem constant_sorted {α : Type} (p : α→Nat) (xs : List α) (r : Nat)
 (constant : ∀x∈xs,p x=r) : xs.Pairwise (fun x y=>p x≤p y) := by
 induction xs with
 | nil=>exact .nil
 | cons x xs ih=>
  apply List.pairwise_cons.mpr
  exact ⟨fun y hy=>by rw [constant x List.mem_cons_self,constant y (List.mem_cons_of_mem x hy)];exact Nat.le_refl r,
   ih (fun y hy=>constant y (List.mem_cons_of_mem x hy))⟩

theorem blocks_sorted {α β : Type} (r : α→Nat) (p : β→Nat) (xs : List α) (f : α→List β)
 (sorted : xs.Pairwise (fun x y=>r x≤r y)) (constant : ∀x∈xs,∀z∈f x,p z=r x) :
 (xs.flatMap f).Pairwise (fun x y=>p x≤p y) := by
 induction xs with
 | nil=>exact .nil
 | cons x xs ih=>
  obtain ⟨head,tail⟩:=List.pairwise_cons.mp sorted
  rw [List.flatMap_cons,List.pairwise_append]
  refine ⟨constant_sorted p (f x) (r x) (constant x List.mem_cons_self),
   ih tail (fun y hy=>constant y (List.mem_cons_of_mem x hy)),?_⟩
  intro a ha b hb
  obtain ⟨y,hy,mem⟩:=List.mem_flatMap.mp hb
  rw [constant x List.mem_cons_self a ha,constant y (List.mem_cons_of_mem x hy) b mem]
  exact head y hy

def edgeKeys (n : Nat) : List (ZeroKey n):=
 (List.finRange n).flatMap (fun i=>(List.finRange n).map (fun j=>edgeKey i j))
def pathKeys {n : Nat} (r : Fin n→Nat) : List (ZeroKey n):=
 (sortRank r (List.finRange n)).flatMap (fun j=>(List.finRange n).map (fun i=>pathKey i j))
def rawOrder {n : Nat} (r : Fin n→Nat) : List (ZeroKey n):=edgeKeys n++pathKeys r

theorem raw_order_length {n : Nat} (r : Fin n→Nat) : (rawOrder r).length=2*n*n := by
 have a : (edgeKeys n).length=n*n:=by
  exact (flat_length (List.finRange n) (fun i=>(List.finRange n).map (fun j=>edgeKey i j)) n
   (fun _ _=>by simp)).trans (by simp)
 have b : (pathKeys r).length=n*n:=by
  exact (flat_length (sortRank r (List.finRange n)) (fun j=>(List.finRange n).map (fun i=>pathKey i j)) n
   (fun _ _=>by simp)).trans (by simp [sort_length])
 rw [rawOrder,List.length_append,a,b,Nat.two_mul,Nat.add_mul]

theorem edge_keys_priority {n : Nat} (r : Fin n→Nat) (key : ZeroKey n) (mem : key∈edgeKeys n) : keyPriority r key=0 := by
 obtain ⟨i,_,h⟩:=List.mem_flatMap.mp mem
 obtain ⟨j,_,rfl⟩:=List.mem_map.mp h
 rfl

theorem path_block_priority {n : Nat} (r : Fin n→Nat) (j : Fin n) (key : ZeroKey n)
 (mem : key∈(List.finRange n).map (fun i=>pathKey i j)) : keyPriority r key=r j+1 := by
 obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
 rfl

theorem raw_order_sorted {n : Nat} (r : Fin n→Nat) :
 (rawOrder r).Pairwise (fun x y=>keyPriority r x≤keyPriority r y) := by
 have edge:=constant_sorted (keyPriority r) (edgeKeys n) 0 (edge_keys_priority r)
 have cols : (sortRank r (List.finRange n)).Pairwise (fun x y=>r x+1≤r y+1):=
  (sort_sorted r _).imp (by intro a b h;omega)
 have paths:=blocks_sorted (fun j=>r j+1) (keyPriority r) (sortRank r (List.finRange n))
  (fun j=>(List.finRange n).map (fun i=>pathKey i j)) cols (fun j _=>path_block_priority r j)
 apply List.pairwise_append.mpr
 refine ⟨edge,paths,?_⟩
 intro x hx y _
 rw [edge_keys_priority r x hx];exact Nat.zero_le _

theorem raw_order_all {n : Nat} (r : Fin n→Nat) (key : ZeroKey n) : key∈rawOrder r := by
 cases key with
 | mk branch i j=>
  cases branch with
  | false=>
   apply List.mem_append_left
   exact List.mem_flatMap.mpr ⟨i,fin_range_complete i,List.mem_map.mpr ⟨j,fin_range_complete j,rfl⟩⟩
  | true=>
   apply List.mem_append_right
   exact List.mem_flatMap.mpr ⟨j,(sort_mem r j _).mpr (fin_range_complete j),List.mem_map.mpr ⟨i,fin_range_complete i,rfl⟩⟩

def schedule {n : Nat} (r : Fin n→Nat) (table : ZeroTable n) : List (ZeroKey n):=
 (rawOrder r).filter (fun k=>(table.lookup k).isSome)

theorem schedule_bound {n : Nat} (r : Fin n→Nat) (table : ZeroTable n) :
 (schedule r table).length≤2*n*n := by
 exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (raw_order_length r))

theorem schedule_sorted {n : Nat} (r : Fin n→Nat) (table : ZeroTable n) :
 (schedule r table).Pairwise (fun x y=>keyPriority r x≤keyPriority r y):=
 (raw_order_sorted r).filter _

theorem schedule_mem {n : Nat} (r : Fin n→Nat) (table : ZeroTable n) (k : ZeroKey n) :
 k∈schedule r table ↔ ∃node,table.lookup k=some node := by
 simp only [schedule,List.mem_filter,raw_order_all,true_and]
 cases table.lookup k <;> simp

def Earlier {α : Type} (x y : α) (xs : List α) : Prop:=
 ∃pre middle post,xs=pre++x::(middle++y::post)

theorem split_mem {α : Type} (x : α) (xs : List α) (mem : x∈xs) : ∃pre post,xs=pre++x::post := by
 induction xs with
 | nil=>simp at mem
 | cons y ys ih=>
  rcases List.mem_cons.mp mem with eq | mem
  · subst y;exact ⟨[],ys,rfl⟩
  · obtain ⟨pre,post,eq⟩:=ih mem
    exact ⟨y::pre,post,by simp only [List.cons_append,eq]⟩

theorem rank_earlier {α : Type} [DecidableEq α] (r : α→Nat) (xs : List α)
 (sorted : xs.Pairwise (fun x y=>r x≤r y)) (a b : α) (ma : a∈xs) (mb : b∈xs) (less : r a<r b) : Earlier a b xs := by
 induction xs with
 | nil=>simp at ma
 | cons x xs ih=>
  obtain ⟨head,tail⟩:=List.pairwise_cons.mp sorted
  by_cases xa : x=a
  · subst x
    have bt : b∈xs:=by rcases List.mem_cons.mp mb with eq | m;subst b;omega;exact m
    obtain ⟨middle,post,eq⟩:=split_mem b xs bt
    exact ⟨[],middle,post,by simp only [List.nil_append,eq]⟩
  · have amem : a∈xs:=by rcases List.mem_cons.mp ma with eq | m;exact False.elim (xa eq.symm);exact m
    have bt : b∈xs:=by
     rcases List.mem_cons.mp mb with eq | m
     · subst x;have h:=head a amem;omega
     · exact m
    obtain ⟨pre,middle,post,eq⟩:=ih tail amem bt
    exact ⟨x::pre,middle,post,by simp only [List.cons_append,eq]⟩

/-- Every join reference is to a present earlier serialized node. -/
theorem zero_join_earlier (I : Instance) (c : Component) (pad neg : Bool)
 (key : ZeroKey (Bridge.vertices I).length) (node : Node (Bridge.vertices I).length (ZeroKey (Bridge.vertices I).length))
 (found : (buildZero I c pad neg).lookup key=some node) (l r : ZeroKey (Bridge.vertices I).length)
 (join : node.instruction=.join l r) :
 Earlier l key (schedule (zeroRank I) (buildZero I c pad neg)) ∧
 Earlier r key (schedule (zeroRank I) (buildZero I c pad neg)) := by
 have good:=zero_nodes_good I c pad neg key node found
 simp only [Good,join] at good
 cases ha : (buildZero I c pad neg).lookup l with
 | none=>simp [ha] at good
 | some a=>
  cases hb : (buildZero I c pad neg).lookup r with
  | none=>simp [ha,hb] at good
  | some b=>
   rw [ha,hb] at good
   have sorted:=schedule_sorted (zeroRank I) (buildZero I c pad neg)
   have mk:=(schedule_mem (zeroRank I) _ key).mpr ⟨node,found⟩
   exact ⟨rank_earlier _ _ sorted l key ((schedule_mem (zeroRank I) _ l).mpr ⟨a,ha⟩) mk good.1,
    rank_earlier _ _ sorted r key ((schedule_mem (zeroRank I) _ r).mpr ⟨b,hb⟩) mk good.2.1⟩
end Ohlc.Witness
