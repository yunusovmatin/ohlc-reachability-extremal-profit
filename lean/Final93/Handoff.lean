import Gate5
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc.Final93
open Storage Bit Arena Tropical Weighted Total WitnessCertificate WitnessFinish GuardedVerifier StoredNodes
attribute [local irreducible] emit actualImage configuration readBuffer

/-- Compose the existing readout and measured array copy. The descriptor is
    borrowed from the serializer. Its capacity is safe only on this trusted
    emitter handoff. Arbitrary certificates still go directly to Gate5.run. -/
def publish {w : Nat} (H : Heap w) (buf : Buffer w) : BitWork (External w) :=
  let r := readBuffer H buf
  let xs := r.value.getD []
  let arr := arrayWork xs buf.length.val
  ⟨⟨arr.value,buf⟩,r.bitOperations+(buf.length.val+arr.charge+20)*fee w⟩

theorem publish_array_exact {w : Nat} (H : Heap w) (buf : Buffer w) :
    (publish H buf).value=⟨((readBuffer H buf).value.getD []).toArray,buf⟩ := by
  simp only [publish,array_work_value]

/-- Capacity in the copy is reserved once. At each prefix j, the next write
    is to slot j and fits the declared address width. -/
theorem publish_contract {w : Nat} (H : Heap w) (buf : Buffer w) (ws : List (Word w))
    (rep : BufferRep H buf ws) (one : buf.segment.val=1) :
    let out := publish H buf
    out.value.words.toList=ws ∧ out.value.claim=buf ∧ BoundaryOK out.value ∧
    out.value.words.size=ws.length ∧
    (∀ i : Fin out.value.words.size,i.val+2<2^w ∧
      out.value.words[i.val]=H.memory buf.segment ⟨i.val+2,by
        have n:=i.isLt
        have size : out.value.words.size=ws.length := by
          simp [out,publish_array_exact,read_buffer_exact H buf ws rep]
        have bound:=rep.extent
        omega⟩) ∧
    out.bitOperations≤(30*ws.length+42)*fee w := by
  dsimp only
  have rd := read_buffer_exact H buf ws rep
  have cost := read_buffer_cost H buf
  rw [rep.length] at cost
  have size : (publish H buf).value.words.size=ws.length := by simp [publish_array_exact,rd]
  have claim : (publish H buf).value.claim=buf := rfl
  have contents : (publish H buf).value.words.toList=ws := by simp [publish_array_exact,rd]
  refine ⟨contents,claim,?_,size,?_,?_⟩
  · unfold BoundaryOK
    rw [claim,size,rep.length]
    exact ⟨one,rfl,rep.extent⟩
  · intro i
    have lim : i.val<ws.length := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq size)
    have bound := rep.extent
    refine ⟨by omega,?_⟩
    have there := rep.cells ⟨i.val,lim⟩
    rw [there]
    have copy := congrArg (fun (xs : List (Word w))=>xs[i.val]?) contents
    simp only [Array.getElem?_toList,List.getElem?_eq_getElem lim,Array.getElem?_eq_getElem i.isLt] at copy
    exact Option.some.inj copy
  · unfold publish
    dsimp only
    rw [rd,Option.getD_some,array_work_charge,rep.length]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at cost ⊢
    omega

def emittedHandoff (I : Instance) (b : Nat) (fit : InputFits I b)
    (e : Serialized (globalWidth I b)) : BitWork (External (globalWidth I b+1)) :=
  let setup := configuration I b
  let w := setup.value+1
  let eq : w=globalWidth I b+1 := congrArg (·+1) (configuration_value I b)
  let r := publish (w:=w) (cast (congrArg Heap eq.symm) e.buffer.heap)
    (cast (congrArg Buffer eq.symm) e.buffer.value)
  ⟨cast (congrArg External eq) r.value,setup.bitOperations+r.bitOperations+8*fee w⟩

theorem handoff_eq (I : Instance) (b : Nat) (fit : InputFits I b)
    (e : Serialized (globalWidth I b)) :
    emittedHandoff I b fit e=
      let w := globalWidth I b+1
      let r := publish (w:=w) e.buffer.heap e.buffer.value
      ⟨r.value,(configuration I b).bitOperations+r.bitOperations+8*fee w⟩ := by
  have aux (k : Nat) (eq : k=globalWidth I b+1) :
      (cast (congrArg External eq)
        (publish (w:=k) (cast (congrArg Heap eq.symm) e.buffer.heap)
          (cast (congrArg Buffer eq.symm) e.buffer.value)).value,
        (publish (w:=k) (cast (congrArg Heap eq.symm) e.buffer.heap)
          (cast (congrArg Buffer eq.symm) e.buffer.value)).bitOperations+8*fee k)=
        ((publish e.buffer.heap e.buffer.value).value,
          (publish e.buffer.heap e.buffer.value).bitOperations+8*fee (globalWidth I b+1)) := by
    subst k
    rfl
  unfold emittedHandoff
  dsimp only
  have z := aux ((configuration I b).value+1) (congrArg (·+1) (configuration_value I b))
  have z₁ := congrArg Prod.fst z
  have z₂ := congrArg Prod.snd z
  dsimp only at z₁ z₂
  rw [z₁,Nat.add_assoc,z₂,←Nat.add_assoc]

theorem actual_handoff (I : Instance) (b : Nat) (fit : InputFits I b) :
    let e := emit I b fit
    let tx := emittedHandoff I b fit e
    let wires := certificateWords (actualImage I b fit)
    tx.value=emittedInput I b fit ∧ tx.value.claim=e.buffer.value ∧
    tx.value.words.toList=wires ∧ BoundaryOK tx.value ∧
    e.buffer.heap.next=2 ∧ e.buffer.heap.allocatedWords=tx.value.words.size+2 ∧
    tx.bitOperations≤(configuration I b).bitOperations+(30*tx.value.words.size+50)*fee (globalWidth I b+1) := by
  dsimp only
  let e := emit I b fit
  let wires := certificateWords (actualImage I b fit)
  obtain ⟨rep,next,words⟩ := emit_buffer I b fit
  obtain ⟨contents,claim,safe,size,_,cost⟩ :=
    publish_contract e.buffer.heap e.buffer.value wires rep (emitted_segment_one I b fit)
  rw [handoff_eq]
  dsimp only
  rw [←size] at words cost
  refine ⟨?_,claim,contents,safe,next,words,?_⟩
  · rw [publish_array_exact]
    rfl
  · change (configuration I b).bitOperations+(publish e.buffer.heap e.buffer.value).bitOperations+
      8*fee (globalWidth I b+1)≤(configuration I b).bitOperations+
      (30*(publish e.buffer.heap e.buffer.value).value.words.size+50)*fee (globalWidth I b+1)
    simp only [Nat.add_mul] at cost ⊢
    omega

end Ohlc.Final93
