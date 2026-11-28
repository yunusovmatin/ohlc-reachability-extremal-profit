import PostShape
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.Gate5
open Storage Bit Arena Tropical RecordStore PostShape

/-- Read exactly the three stored return fields. The weight wire is retained
    so the score directory can copy it without re-encoding signed integers. -/
def capture {q : Nat} (large : 12<2^q) (H : Heap q) (p : Word q) :
    BitWork (Option (Wire q)) :=
  let a := readWord H p ⟨2,by omega⟩
  let b := readWord H p ⟨3,by omega⟩
  let c := readWord H p ⟨4,by omega⟩
  ⟨if a.value.val=0 then none else some ⟨b.value,c.value⟩,
    a.bitOperations+b.bitOperations+c.bitOperations+12*fee q⟩

theorem capture_exact {q : Nat} (large : 12<2^q) (H : Heap q) (p : Word q) :
    (capture large H p).value.map decodeWire=(readOptional H large p).value ∧
    (capture large H p).bitOperations=(readOptional H large p).bitOperations := by
  refine ⟨?_,rfl⟩
  simp only [capture,readOptional,optionalDecode]
  split <;> rfl

abbrev Scores (q : Nat) := Bank q 20

def initial (q : Nat) (space : 22<2^q) : BitWork (Scores q) :=
  let a := allocate (emptyHeap q) (zeroWord q) 20 space
    (by change 2<_;omega) (fun _=>⟨zeroWord q,fee q⟩)
  ⟨⟨a.heap,a.value,space,by dsimp only [a];rw [allocate_id,allocate_next];omega,
    by dsimp only [a];exact allocate_length _ _ _ _ _ _⟩,a.bitOperations+8*fee q⟩

theorem initial_contract (q : Nat) (space : 22<2^q) :
    (initial q space).value.heap.allocatedWords=22 ∧
    (initial q space).value.heap.next=2 ∧
    (initial q space).bitOperations≤73*fee q := by
  unfold initial
  dsimp only
  rw [allocate_words,allocate_next]
  have bound := allocate_cost (emptyHeap q) (zeroWord q) 20 space
    (by change 2<_;omega) (fun _=>⟨zeroWord q,fee q⟩) (fee q) (fun _=>Nat.le_refl _)
  simp only [emptyHeap] at *
  exact ⟨trivial,trivial,by omega⟩

def scoreCell (id : Fin 10) (field : Fin 2) : Fin 20 :=
  ⟨2*id.val+field.val,by have hi:=id.isLt; have hf:=field.isLt; omega⟩

def update {q : Nat} (dst : Scores q) (i : Fin 20) (x : Word q) : BitWork (Scores q) :=
  let off : Word q := ⟨i.val+2,by have s:=dst.space;have h:=i.isLt;omega⟩
  let a := writeWord dst.heap dst.ptr off x
  ⟨⟨a.heap,dst.ptr,dst.space,dst.live,by
    change ((putWord dst.heap dst.ptr off x).memory dst.ptr ⟨1,by have s:=dst.space;omega⟩).val = 20
    rw [put_other_offset _ _ _ _ _ _ (by intro eq;have h:=congrArg Fin.val eq;change 1=i.val+2 at h;omega)]
    exact dst.extent⟩,a.bitOperations+8*fee q⟩

theorem update_get {q : Nat} (dst : Scores q) (i j : Fin 20) (x : Word q) :
    (raw (update dst i x).value j).value=if j=i then x else (raw dst j).value := by
  by_cases h : j=i
  · subst j
    simp only [if_true,raw,readWord,update,writeWord,put_same]
  · have ne (a b : Word q) (va : a.val=j.val+2) (vb : b.val=i.val+2) : a≠b := by
      intro e
      apply h
      apply Fin.ext
      have c:=congrArg Fin.val e
      omega
    simp only [if_neg h,raw,readWord,update,writeWord]
    exact put_other_offset _ _ _ _ _ _ (ne _ _ rfl rfl)

def putScore {q : Nat} (dst : Scores q) (i : Fin 10) (p : Wire q) : BitWork (Scores q) :=
  let a := update dst (scoreCell i 0) p.tag
  let b := update a.value (scoreCell i 1) p.payload
  ⟨b.value,a.bitOperations+b.bitOperations+8*fee q⟩

def loadScore {q : Nat} (dst : Scores q) (i : Fin 10) : BitWork Weight :=
  let a := raw dst (scoreCell i 0)
  let b := raw dst (scoreCell i 1)
  ⟨decodeWire ⟨a.value,b.value⟩,a.bitOperations+b.bitOperations+12*fee q⟩

theorem score_cell_inj {i j : Fin 10} {a b : Fin 2} (eq : scoreCell i a=scoreCell j b) :
    i=j ∧ a=b := by
  have h:=congrArg Fin.val eq
  change 2*i.val+a.val=2*j.val+b.val at h
  have x:=a.isLt
  have y:=b.isLt
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

theorem put_score_value {q : Nat} (dst : Scores q) (i j : Fin 10) (p : Wire q) :
    (loadScore (putScore dst i p).value j).value=
      if j=i then decodeWire p else (loadScore dst j).value := by
  unfold loadScore putScore
  dsimp only
  simp only [update_get]
  by_cases h : j=i
  · subst j
    have neq : scoreCell i 0≠scoreCell i 1 := by
      intro e;have h:=(score_cell_inj e).2;exact (by decide : (0:Fin 2)≠1) h
    simp only [if_true,if_neg neq]
  · have ne (a b : Fin 2) : scoreCell j a≠scoreCell i b := fun e=>h (score_cell_inj e).1
    simp only [if_neg h,if_neg (ne _ _)]

theorem put_score_contract {q : Nat} (dst : Scores q) (i : Fin 10) (p : Wire q) :
    (putScore dst i p).value.ptr=dst.ptr ∧
    (putScore dst i p).value.heap.next=dst.heap.next ∧
    (putScore dst i p).value.heap.allocatedWords=dst.heap.allocatedWords ∧
    (putScore dst i p).bitOperations=26*fee q := by
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [putScore,update,writeWord]
  omega

theorem load_score_cost {q : Nat} (dst : Scores q) (i : Fin 10) :
    (loadScore dst i).bitOperations=14*fee q := by
  simp only [loadScore,raw,readWord]
  omega

end Ohlc.Gate5
