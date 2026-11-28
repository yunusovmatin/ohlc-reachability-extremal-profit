import Ohlc.LoopResourceBounds

set_option autoImplicit false
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

section Run
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
  (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
  (dim : Dimension (globalWidth I b) vs.length)

theorem consume_prefix (pref suffix : List Code) (s : Cursor I b C c)
    (bound : pref.length≤s.remaining) (cost : Nat)
    (D : Scatter.Matrices vs.length) (matrices : PairRep s.heap s.refs dim D)
    (codes : CodesRep s.heap (global_large I b) s.ptr (pref++suffix)) :
    PairRep (consume I b fit C c pad neg vs agree dim pref.length s bound cost).1.heap
      (consume I b fit C c pad neg vs agree dim pref.length s bound cost).1.refs dim
      (GraphBit.scatterLoop I b C c pad neg vs agree pref D).value ∧
    CodesRep (consume I b fit C c pad neg vs agree dim pref.length s bound cost).1.heap (global_large I b)
      (consume I b fit C c pad neg vs agree dim pref.length s bound cost).1.ptr suffix := by
  induction pref generalizing s cost D with
  | nil =>
    have eq:=consume_zero_state I b fit C c pad neg vs agree dim s bound cost
    exact ⟨cursor_rep_eq _ _ dim _ eq matrices,cursor_codes_eq _ _ suffix eq codes⟩
  | cons e pref ih =>
    have positive : 0<s.remaining := by simp only [List.length_cons] at bound; omega
    let moved:=tick I b fit C c pad neg vs agree dim s
    have headCodes : CodesRep s.heap (global_large I b) s.ptr (e::(pref++suffix)) := codes
    have after:=tick_rep I b fit C c pad neg vs agree dim s positive D matrices e _ headCodes
    have tail:=tick_tail I b fit C c pad neg vs agree dim s positive e _ headCodes
    have nextBound : pref.length≤moved.1.remaining := by
      have rem:=tick_remaining I b fit C c pad neg vs agree dim s positive
      change moved.1.remaining=s.remaining-1 at rem
      simp only [List.length_cons] at bound
      omega
    have rest:=ih moved.1 nextBound (cost+moved.2+8*fee (globalWidth I b))
      (GraphBit.scatterStep I b C c pad neg vs agree D e).value after tail
    have eq:=consume_succ_state I b fit C c pad neg vs agree dim pref.length s bound cost
    constructor
    · exact cursor_rep_eq _ _ dim _ eq rest.1
    · exact cursor_codes_eq _ _ suffix eq rest.2

theorem consume_full (es : List Code) (s : Cursor I b C c) (length : es.length=s.remaining)
    (cost : Nat) (D : Scatter.Matrices vs.length) (matrices : PairRep s.heap s.refs dim D)
    (codes : CodesRep s.heap (global_large I b) s.ptr es) :
    PairRep (consume I b fit C c pad neg vs agree dim es.length s (by omega) cost).1.heap
      (consume I b fit C c pad neg vs agree dim es.length s (by omega) cost).1.refs dim
      (GraphBit.scatterLoop I b C c pad neg vs agree es D).value ∧
    (consume I b fit C c pad neg vs agree dim es.length s (by omega) cost).1.ptr=zeroWord (globalWidth I b) ∧
    (consume I b fit C c pad neg vs agree dim es.length s (by omega) cost).1.remaining=0 := by
  have result:=consume_prefix I b fit C c pad neg vs agree dim es [] s (by omega) cost D matrices
    (by simpa only [List.append_nil] using codes)
  exact ⟨result.1,codes_nil _ _ _ result.2,by rw [consume_remaining,length]; omega⟩

end Run
end Loop
end Ohlc
