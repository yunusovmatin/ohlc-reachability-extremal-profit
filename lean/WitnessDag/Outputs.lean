import WitnessDag.TenQueries
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace Ohlc.Witness
open Tropical Weighted Efficient

theorem result_values_reference (I : Instance) : resultValues I (tenQueries I)=Preparation.evaluate I := by
 have ml:=group_uniform markedLow false (by intro k h;simp only [markedLow,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl <;> rfl) I (tenQueries I)
 have mh:=group_uniform markedHigh true (by intro k h;simp only [markedHigh,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl <;> rfl) I (tenQueries I)
 have ql:=group_uniform quotaLow false (by intro k h;simp only [quotaLow,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl <;> rfl) I (tenQueries I)
 have qh:=group_uniform quotaHigh true (by intro k h;simp only [quotaHigh,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl <;> rfl) I (tenQueries I)
 rw [resultValues,ml,mh,ql,qh,←TenStore.assembled_expected]
 simp only [Bool.false_eq_true,if_false,if_true,markedLow,markedHigh,quotaLow,quotaHigh,aggregate,
  choose_infinity_right,cached_scalar_value,TenStore.componentAt,TenStore.signAt,TenStore.assembledValue,
  TenStore.expected,←component_reference,componentValue,maxChoose,negate_involution]

theorem result_values_a3 (I : Instance) (b : Nat) (fit : Bit.InputFits I b) :
 resultValues I (tenQueries I)=(TenStore.evaluate I b fit).value := by
 rw [result_values_reference,TenStore.evaluate_value]

theorem group_winner_facts (I : Instance) (states : TenStore.Ten (State (Bridge.vertices I).length)) (ids : List (Fin 10))
 (winner : Winner (Bridge.vertices I).length) (chosen : selectGroup I states ids=some winner) :
 winner.index∈ids ∧ ∃r,(TenStore.get states winner.index).roots.cells[Bridge.sourceIndex I][Bridge.terminalIndex I (TenStore.componentAt winner.index)]=some r ∧
 r.reference=winner.reference ∧ r.gain=winner.signedGain ∧ winner.profit=Bridge.sign (TenStore.signAt winner.index) winner.signedGain := by
 cases picked : select (cachedScalar I states) ids with
 | none=>simp [selectGroup,picked] at chosen
 | some pair=>
  rcases pair with ⟨k,w⟩
  have facts:=select_member (cachedScalar I states) ids k w picked
  cases found : (TenStore.get states k).roots.cells[(Bridge.sourceIndex I).val][(Bridge.terminalIndex I (TenStore.componentAt k)).val] with
  | none=>simp [selectGroup,picked,Fin.getElem_fin,found] at chosen
  | some r=>
   have eq : winner=⟨k,r.reference,w,Bridge.sign (TenStore.signAt k) w⟩:=by
    simpa only [selectGroup,picked,Fin.getElem_fin,found,Option.some.injEq] using chosen.symm
   subst winner
   have cost : r.gain=w:=by
    have val:=facts.2
    simpa only [cachedScalar,Fin.getElem_fin,found,rootWeight,Weight.finite.injEq] using val
   exact ⟨facts.1,r,found,rfl,cost,rfl⟩

theorem sign_involution (neg : Bool) (w : Int) : Bridge.sign neg (Bridge.sign neg w)=w := by cases neg <;> simp [Bridge.sign]

theorem selected_winner_decode (I : Instance) (ids : List (Fin 10)) (winner : Winner (Bridge.vertices I).length)
 (chosen : selectGroup I (tenQueries I) ids=some winner) :
 let c:=TenStore.componentAt winner.index
 let neg:=TenStore.signAt winner.index
 let state:=query I c true neg (budget I.params c)
 ∃node es,state.pool.lookup winner.reference=some node ∧ node.count=budget I.params c ∧ node.gain=winner.signedGain ∧
 expand state.pool.lookup (refPriority I winner.reference) winner.reference=some es ∧
 PaddedWalk I c sourceVertex es (.terminal c.terminal) (budget I.params c) winner.profit := by
 obtain ⟨_,r,found,reference,gain,profit⟩:=group_winner_facts I (tenQueries I) ids winner chosen
 rw [ten_queries_at] at found
 let c:=TenStore.componentAt winner.index
 let neg:=TenStore.signAt winner.index
 let state:=query I c true neg (budget I.params c)
 obtain ⟨node,lookup,start,finish,count,value⟩:=(query_correct I c true neg _).2 _ _ r found
 obtain ⟨es,w,decoded,walk,signed⟩:=expansion_checked I c true neg (refPriority I) state.pool.lookup
  (query_correct I c true neg _).1 (refPriority I r.reference) r.reference node lookup (Nat.le_refl _)
 have score : winner.profit=w:=by
  rw [profit,←gain,←value,signed]
  exact sign_involution neg w
 rw [start,finish,count,query_count,Bridge.decode_source_index,Bridge.decode_terminal_index] at walk
 rw [reference] at lookup decoded
 have countEq : node.count=budget I.params c:=count.trans (query_count I c true neg _)
 have gainEq : node.gain=winner.signedGain:=value.trans gain
 exact ⟨node,es,lookup,countEq,gainEq,decoded,by rw [score];exact walk⟩

theorem selected_winner_physical (I : Instance) (ids : List (Fin 10)) (winner : Winner (Bridge.vertices I).length)
 (chosen : selectGroup I (tenQueries I) ids=some winner) (gap : GaplessFrom I.first.O I.bars) :
 let c:=TenStore.componentAt winner.index
 let neg:=TenStore.signAt winner.index
 let state:=query I c true neg (budget I.params c)
 ∃node es completed, ∃execution : DetailedExecution I,
 state.pool.lookup winner.reference=some node ∧
 expand state.pool.lookup (refPriority I winner.reference) winner.reference=some es ∧
 Accepted I c (stripPadding es) completed winner.profit ∧ budget I.params c=completed+paddingCount es ∧
 execution.terminal.control.completed=completed ∧ terminalControl c.terminal completed execution.terminal.control ∧
 schedulePeaks I.params initial execution.ticks=walkPeaks es ∧ objective I.params c execution.finalPrice execution.terminal=winner.profit := by
 let c:=TenStore.componentAt winner.index
 let neg:=TenStore.signAt winner.index
 obtain ⟨node,es,found,_,_,decoded,walk⟩:=selected_winner_decode I ids winner chosen
 obtain ⟨completed,accepted,total⟩:=erase_to_accepted I c es winner.profit walk
 obtain ⟨execution,peaks,count,kind,score⟩:=accepted_physical_soundness I c gap (stripPadding es) completed winner.profit accepted
 exact ⟨node,es,completed,execution,found,decoded,accepted,total,count,kind,peaks.trans (padding_preserves_peak_list es),score⟩
end Ohlc.Witness
