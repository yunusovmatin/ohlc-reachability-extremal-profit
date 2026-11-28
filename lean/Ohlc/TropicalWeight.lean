import Std

set_option autoImplicit false

namespace Ohlc
namespace Tropical

/-- Absence means +infinity for minimisation and -infinity after sign duality. -/
inductive Weight where
  | infinity
  | finite (value : Int)
  deriving DecidableEq, Repr

def choose : Weight → Weight → Weight
  | .infinity,b => b
  | a,.infinity => a
  | .finite a,.finite b => .finite (min a b)

def times : Weight → Weight → Weight
  | .finite a,.finite b => .finite (a+b)
  | _,_ => .infinity

def negate : Weight → Weight
  | .infinity => .infinity
  | .finite a => .finite (-a)

def maxChoose (a b : Weight) : Weight := negate (choose (negate a) (negate b))

def Below : Weight → Weight → Prop
  | .infinity,.infinity => True
  | .infinity,.finite _ => False
  | .finite _,.infinity => True
  | .finite a,.finite b => a≤b

theorem choose_assoc (a b c : Weight) : choose (choose a b) c=choose a (choose b c) := by
  cases a <;> cases b <;> cases c <;> simp only [choose]
  congr 1
  omega

theorem choose_comm (a b : Weight) : choose a b=choose b a := by
  cases a <;> cases b <;> simp only [choose]
  congr 1
  omega

theorem choose_idempotent (a : Weight) : choose a a=a := by
  cases a <;> simp [choose]

theorem choose_infinity_left (a : Weight) : choose .infinity a=a := by cases a <;> rfl
theorem choose_infinity_right (a : Weight) : choose a .infinity=a := by cases a <;> rfl

theorem times_assoc (a b c : Weight) : times (times a b) c=times a (times b c) := by
  cases a <;> cases b <;> cases c <;> simp only [times]
  exact congrArg Weight.finite (Int.add_assoc _ _ _)

theorem times_comm (a b : Weight) : times a b=times b a := by
  cases a <;> cases b <;> simp only [times]
  exact congrArg Weight.finite (Int.add_comm _ _)

theorem times_unit_left (a : Weight) : times (.finite 0) a=a := by cases a <;> simp [times]
theorem times_unit_right (a : Weight) : times a (.finite 0)=a := by cases a <;> simp [times]
theorem times_infinity_left (a : Weight) : times .infinity a=.infinity := by cases a <;> rfl
theorem times_infinity_right (a : Weight) : times a .infinity=.infinity := by cases a <;> rfl

theorem times_choose_left (a b c : Weight) :
    times a (choose b c)=choose (times a b) (times a c) := by
  cases a <;> cases b <;> cases c <;> simp only [choose,times]
  congr 1
  omega

theorem times_choose_right (a b c : Weight) :
    times (choose a b) c=choose (times a c) (times b c) := by
  rw [times_comm, times_choose_left]
  rw [times_comm c a,times_comm c b]

theorem negate_involution (a : Weight) : negate (negate a)=a := by cases a <;> simp [negate]

theorem negate_times (a b : Weight) :
    negate (times a b)=times (negate a) (negate b) := by
  cases a <;> cases b <;> simp only [times,negate]
  congr 1
  omega

theorem negate_choose (a b : Weight) :
    negate (choose a b)=maxChoose (negate a) (negate b) := by
  simp only [maxChoose,negate_involution]

theorem max_choose_finite (a b : Int) :
    maxChoose (.finite a) (.finite b)=.finite (max a b) := by
  simp only [maxChoose,negate,choose]
  congr 1
  omega

theorem max_choose_assoc (a b c : Weight) :
    maxChoose (maxChoose a b) c=maxChoose a (maxChoose b c) := by
  simp only [maxChoose,negate_involution,choose_assoc]

theorem max_choose_comm (a b : Weight) : maxChoose a b=maxChoose b a := by
  simp only [maxChoose,choose_comm]

theorem below_reflexive (a : Weight) : Below a a := by cases a <;> simp [Below]

theorem below_transitive (a b c : Weight) (ab : Below a b) (bc : Below b c) : Below a c := by
  cases a <;> cases b <;> cases c <;> simp_all [Below] <;> omega

theorem choose_below_left (a b : Weight) : Below (choose a b) a := by
  cases a <;> cases b <;> simp [choose,Below] <;> omega

theorem choose_below_right (a b : Weight) : Below (choose a b) b := by
  rw [choose_comm]
  exact choose_below_left b a

theorem below_choose (a b c : Weight) :
    Below a (choose b c) ↔ Below a b ∧ Below a c := by
  cases a <;> cases b <;> cases c <;> simp [choose,Below] <;> omega

/-- A finite value is an attained minimum; infinity denotes an empty support. -/
def Represents (w : Weight) (P : Int → Prop) : Prop :=
  match w with
  | .infinity => ∀ z, ¬ P z
  | .finite z => P z ∧ ∀ x, P x → z≤x

theorem represents_choose (a b : Weight) (P Q : Int → Prop)
    (ha : Represents a P) (hb : Represents b Q) :
    Represents (choose a b) (fun z => P z ∨ Q z) := by
  cases a with
  | infinity =>
    cases b with
    | infinity =>
      intro z h
      rcases h with h | h
      · exact ha z h
      · exact hb z h
    | finite b =>
      exact ⟨Or.inr hb.1,fun z hz => by
        rcases hz with hz | hz
        · exact False.elim (ha z hz)
        · exact hb.2 z hz⟩
  | finite a =>
    cases b with
    | infinity =>
      exact ⟨Or.inl ha.1,fun z hz => by
        rcases hz with hz | hz
        · exact ha.2 z hz
        · exact False.elim (hb z hz)⟩
    | finite b =>
      by_cases he : a≤b
      · change Represents (.finite (min a b)) _
        rw [show min a b=a by omega]
        exact ⟨Or.inl ha.1,fun z hz => by
          rcases hz with hz | hz
          · exact ha.2 z hz
          · have hh := hb.2 z hz; omega⟩
      · change Represents (.finite (min a b)) _
        rw [show min a b=b by omega]
        exact ⟨Or.inr hb.1,fun z hz => by
          rcases hz with hz | hz
          · have hh := ha.2 z hz; omega
          · exact hb.2 z hz⟩

theorem represents_times (a b : Weight) (P Q : Int → Prop)
    (ha : Represents a P) (hb : Represents b Q) :
    Represents (times a b) (fun z => ∃ x y, P x ∧ Q y ∧ z=x+y) := by
  cases a with
  | infinity =>
    intro z h
    obtain ⟨x,y,hx,hy,_⟩ := h
    exact ha x hx
  | finite a =>
    cases b with
    | infinity =>
      intro z h
      obtain ⟨x,y,hx,hy,_⟩ := h
      exact hb y hy
    | finite b =>
      exact ⟨⟨a,b,ha.1,hb.1,rfl⟩,fun z hz => by
        obtain ⟨x,y,hx,hy,he⟩ := hz
        have ax := ha.2 x hx
        have by' := hb.2 y hy
        omega⟩

end Tropical
end Ohlc
