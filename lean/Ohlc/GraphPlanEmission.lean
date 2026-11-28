import Ohlc.GraphSummaryCompleteness

set_option autoImplicit false

namespace Ohlc
namespace Weighted

theorem one_edge (I : Instance) (e : Code) (edge : PhysicalEdge I e) :
    PhysicalWalk I (source I e) [e] (target I e) (resource e) (weight I e) := by
  simpa only [Nat.add_zero,Int.add_zero] using Walk.cons edge (Walk.nil (target I e))

theorem post_plan_emission (I : Instance) (i : Nat) (hi : i<N I)
    {z : Bool} {ms : List Int} {out : Finish}
    (plan : PostPlan I.params (bar I i) I.critical z ms out) :
    ∃ es, PhysicalWalk I (.postLoss i z) es (finishVertex (i+1) out)
      ms.length (gains I.params ms) ∧ walkPeaks es=ms := by
  induction plan with
  | waiting close =>
    have edge : PhysicalEdge I (.finishWaiting i) :=
      ⟨⟨hi,close⟩,hi,⟨by omega,trivial,close⟩⟩
    exact ⟨[.finishWaiting i],by simpa [resource,weight,gains] using one_edge I _ edge,rfl⟩
  | active z h critical high bounds supplied =>
    have edge : PhysicalEdge I (.finishActive i z h) :=
      ⟨⟨hi,critical,high,bounds.1,bounds.2,supplied⟩,hi,
        ⟨by omega,critical,bounds.1,by
          change h≤(bar I i).C+I.params.d-1
          have hb := bounds.2
          omega⟩⟩
    exact ⟨[.finishActive i z h],by simpa [resource,weight,gains] using one_edge I _ edge,rfl⟩
  | loss z f fs out critical domain losing tail ih =>
    obtain ⟨es,walk,peaks⟩ := ih
    have edge : PhysicalEdge I (.repeatLoss i z f) := ⟨⟨hi,critical,domain,losing⟩,hi,hi⟩
    refine ⟨.repeatLoss i z f::es,?_,?_⟩
    · simpa only [resource,weight,gains,List.length_cons,Nat.add_comm 1 fs.length] using
        Walk.cons edge walk
    · simp only [walkPeaks,List.flatMap_cons,codePeaks,List.singleton_append]
      simpa only [walkPeaks] using congrArg (List.cons f) peaks
  | disable z f critical domain =>
    have edge : PhysicalEdge I (.repeatDisable i z f) := ⟨⟨hi,critical,domain⟩,hi,trivial⟩
    exact ⟨[.repeatDisable i z f],by simpa [resource,weight,gains] using one_edge I _ edge,rfl⟩

def finishRetained (I : Instance) : Finish → Prop
  | .live l => liveRetained I l
  | .disabled _ => True

theorem no_stop_valid (P : Params) (b : Candle) (l : Live)
    (incoming : l.valid P b.O) (guard : noStopGuard P b l) :
    (noStopTarget P b l).valid P b.C := by
  have hc := b.close_bounds
  cases l with
  | waiting =>
    by_cases he : b.H<P.E
    · simp only [noStopTarget,if_pos he,Live.valid]; omega
    · simp only [noStopTarget,if_neg he,Live.valid]
      change b.H<P.E ∨ (P.E≤b.H ∧ b.H-P.d<b.C) at guard
      omega
  | active h =>
    change max P.E b.O≤h ∧ h≤b.O+P.d-1 at incoming
    change h-P.d<b.L ∧ max h b.H-P.d<b.C at guard
    change max P.E b.C≤max h b.H ∧ max h b.H≤b.C+P.d-1
    omega

theorem candle_plan_emission (I : Instance) (i : Nat) (hi : i<N I)
    (l : Live) {ms : List Int} {out : Finish}
    (plan : CandlePlan I.params (bar I i) I.critical l ms out)
    (sourceValid : vertexValid I (.boundary i l))
    (opening : (bar I i).O=boundaryPrice I i)
    (retained : finishRetained I out) :
    ∃ es, PhysicalWalk I (.boundary i l) es (finishVertex (i+1) out)
      ms.length (gains I.params ms) ∧ walkPeaks es=ms := by
  cases plan with
  | noStop guard =>
    have localValid : l.valid I.params (bar I i).O := by
      rw [opening]; exact sourceValid.2.2
    have finalValid : vertexValid I (target I (.noStop i l)) :=
      ⟨by omega,retained,no_stop_valid I.params (bar I i) l localValid guard⟩
    have edge : PhysicalEdge I (.noStop i l) :=
      ⟨⟨hi,sourceValid.2.1,guard⟩,sourceValid,finalValid⟩
    exact ⟨[.noStop i l],by simpa [resource,weight,gains] using one_edge I _ edge,rfl⟩
  | loss f fs out critical domain losing tail =>
    obtain ⟨es,walk,peaks⟩ := post_plan_emission I i hi tail
    have edge : PhysicalEdge I (.firstLoss i l f) :=
      ⟨⟨hi,sourceValid.2.1,critical,domain,losing⟩,sourceValid,hi⟩
    refine ⟨.firstLoss i l f::es,?_,?_⟩
    · simpa only [resource,weight,gains,List.length_cons,Nat.add_comm 1 fs.length] using
        Walk.cons edge walk
    · simp only [walkPeaks,List.flatMap_cons,codePeaks,List.singleton_append]
      simpa only [walkPeaks] using congrArg (List.cons f) peaks
  | disable f critical domain =>
    have edge : PhysicalEdge I (.firstDisable i l f) :=
      ⟨⟨hi,sourceValid.2.1,critical,domain⟩,sourceValid,trivial⟩
    exact ⟨[.firstDisable i l f],by simpa [resource,weight,gains] using one_edge I _ edge,rfl⟩

end Weighted
end Ohlc
