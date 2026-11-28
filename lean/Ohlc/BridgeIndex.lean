import Ohlc.GraphZeroBounds

set_option autoImplicit false
namespace Ohlc
namespace Bridge
open Weighted

instance liveValidDec (P : Params) (p : Int) (l : Live) : Decidable (l.valid P p) := by
  cases l <;> dsimp [Live.valid] <;> infer_instance
instance retainedDec (I : Instance) (l : Live) : Decidable (liveRetained I l) := by
  cases l <;> dsimp [liveRetained] <;> infer_instance
instance vertexDec (I : Instance) (v : Vertex) : Decidable (vertexValid I v) := by
  cases v <;> dsimp [vertexValid] <;> infer_instance
instance noStopDec (P : Params) (b : Candle) (l : Live) : Decidable (noStopGuard P b l) := by
  cases l <;> dsimp [noStopGuard] <;> infer_instance
instance firstDec (P : Params) (b : Candle) (l : Live) (f : Int) : Decidable (firstDomain P b l f) := by
  cases l <;> dsimp [firstDomain] <;> infer_instance
instance newDec (P : Params) (b : Candle) (f : Int) : Decidable (newDomain P b f) := by
  dsimp [newDomain]; infer_instance
instance guardDec (I : Instance) (e : Code) : Decidable (codeGuard I e) := by
  cases e <;> dsimp [codeGuard] <;> infer_instance
instance physicalDec (I : Instance) (e : Code) : Decidable (PhysicalEdge I e) := by
  dsimp [PhysicalEdge]; infer_instance
instance paddedDec (I : Instance) (c : Component) (e : Code) : Decidable (PaddedEdge I c e) := by
  dsimp [PaddedEdge]; infer_instance

def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x::xs => if x∈unique xs then unique xs else x::unique xs

theorem mem_unique {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    x∈unique xs ↔ x∈xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [unique]
    split
    · rename_i hy
      have hyy := (ih y).mp hy
      rw [ih x,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun he => he ▸ hyy) id⟩
    · simp only [List.mem_cons,ih]

theorem unique_nodup {α : Type} [DecidableEq α] (xs : List α) : (unique xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [unique]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨‹_›,ih⟩

def locate {α : Type} [DecidableEq α] (xs : List α) (x : α) (mem : x∈xs) : Fin xs.length :=
  match xs with
  | [] => False.elim (List.not_mem_nil mem)
  | y::ys => if h : x=y then ⟨0,by simp⟩ else
      (locate ys x ((List.mem_cons.mp mem).resolve_left h)).succ

theorem locate_value {α : Type} [DecidableEq α] (xs : List α) (x : α) (mem : x∈xs) :
    xs[locate xs x mem]=x := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons y ys ih =>
    by_cases h : x=y
    · subst x; simp [locate]
    · simp only [locate,dif_neg h]
      exact ih _

def vertices (I : Instance) : List Vertex :=
  unique ((vertexCandidates I).filter (fun v => decide (vertexValid I v)))
abbrev Index (I : Instance) := Fin (vertices I).length
def decode (I : Instance) (i : Index I) : Vertex := (vertices I)[i]

theorem vertex_mem (I : Instance) (v : Vertex) : v∈vertices I ↔ vertexValid I v := by
  rw [vertices,mem_unique,List.mem_filter]
  simp only [decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨valid_vertex_finite I v h,h⟩⟩

theorem decode_valid (I : Instance) (i : Index I) : vertexValid I (decode I i) :=
  (vertex_mem I _).mp (List.getElem_mem i.isLt)

def encode (I : Instance) (v : Vertex) (valid : vertexValid I v) : Index I :=
  locate (vertices I) v ((vertex_mem I v).mpr valid)

theorem decode_encode (I : Instance) (v : Vertex) (valid : vertexValid I v) :
    decode I (encode I v valid)=v := locate_value ..

theorem decode_injective (I : Instance) (i j : Index I) (eq : decode I i=decode I j) : i=j := by
  apply Fin.ext
  apply List.getElem?_inj i.isLt (unique_nodup _)
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
  exact congrArg some eq

theorem encode_decode (I : Instance) (i : Index I) :
    encode I (decode I i) (decode_valid I i)=i :=
  decode_injective I _ _ (decode_encode I _ _)

def Legal (I : Instance) (c : Component) (pad : Bool) (e : Code) : Prop :=
  if pad then PaddedEdge I c e else PhysicalEdge I e
instance legalDec (I : Instance) (c : Component) (pad : Bool) (e : Code) : Decidable (Legal I c pad e) := by
  unfold Legal; infer_instance

theorem legal_padded (I : Instance) (c : Component) (pad : Bool) (e : Code)
    (legal : Legal I c pad e) : PaddedEdge I c e := by
  cases pad with
  | false => exact Or.inl legal
  | true => exact legal

theorem legal_source (I : Instance) (c : Component) (pad : Bool) (e : Code)
    (legal : Legal I c pad e) : vertexValid I (source I e) := by
  rcases legal_padded I c pad e legal with h | ⟨rfl,_⟩
  · exact h.2.1
  · trivial

theorem legal_target (I : Instance) (c : Component) (pad : Bool) (e : Code)
    (legal : Legal I c pad e) : vertexValid I (target I e) :=
  Algorithm.padded_target_valid I c e (legal_padded I c pad e legal)

theorem legal_finite (I : Instance) (c : Component) (pad : Bool) (e : Code)
    (legal : Legal I c pad e) : e∈paddedCandidates I c :=
  padded_edge_finite I c e (legal_padded I c pad e legal)

theorem resource_binary (e : Code) : resource e=0 ∨ resource e=1 := by cases e <;> simp [resource]

end Bridge
end Ohlc
