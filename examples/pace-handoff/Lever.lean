import PaceTrial

/- The online version sees the displayed tables at the mark and
   at the present step. There is no proposed stopping time, no
   population size and no arithmetic classification in the rule. -/
noncomputable section
namespace Lever
open Pattern Flow Pace
open Classical
abbrev Face := ℕ → ℕ → ℝ

/-- The visible display has zeros outside the triangle. -/
def see (w : Rates) (j : ℕ) : Face :=
  fun r f => if r≤j then cell w j r f else 0

def tip (A : Face) (t : ℕ) :=
  0<A t 1 ∧ ∀ j, 0<A j 1 → j≤t

def newDate (old now : Face) :=
  ∃ j, 0<now j 1 ∧ old j 1=0

/-- Preview the effect of the next change at each occupied reading.
    A previous pace and a hold must have occurred. -/
def registers (now : Face) (t : ℕ) :=
  ∀ r f, 0<now r f → 0<f → f<t → f*(t+1)≠(f+1)*r

def fire (old now : Face) :=
  newDate old now ∧ ∃ t, tip now t ∧ registers now t

def release (old now : Face) : ℝ := if fire old now then now 1 1 else now 1 1 / 2

/-- Before the mark, pay half the weight on the very first
    one-change reading. From the mark on, consult the two faces.
    This amount is paid by EACH old pattern, not once per cell. -/
structure Runs (n : ℕ) (x : ℝ) (w : Rates) : Prop where
  legal : Law w
  initial : w 1 1=x
  before : ∀ j, 1≤j → j<n → w (j+1) (j+1)=see w j 1 1/2
  later : ∀ j, n≤j → w (j+1) (j+1)=release (see w n) (see w j)

def populated (w : Rates) (s : ℕ) := ∀ r, r≤s → 0<w s r

variable {n j t : ℕ} {w : Rates}

theorem one (w : Rates) (l : 1≤j) : see w j 1 1=w j 1 := by
  rw [see,ite_eq_left l,cell,diagonal,Nat.cast_one,one_mul]

theorem actual {r f} (p : populated w j) (x : 0<f) :
    0<see w j r f ↔ f≤r ∧ r≤j := by
  by_cases l : r≤j
  · rw [see,ite_eq_left l,cell,and_iff_left l]
    constructor
    · intro a
      by_contra! z
      rw [Pattern.absent z,Nat.cast_zero,zero_mul] at a
      exact lt_irrefl _ a
    intro b
    apply mul_pos _ (p _ l)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero x.ne'
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
    exact_mod_cast Nat.choose_pos (show u≤v by omega)
  simp [see,l]

theorem latest (p : populated w j) (pos : 1≤j) :
    tip (see w j) t ↔ t=j := by
  have occ (r) : 0<see w j r 1 ↔ 1≤r ∧ r≤j := actual p (by decide)
  constructor
  · rintro ⟨v,g⟩
    exact le_antisymm ((occ t).mp v).2 (g j ((occ j).mpr ⟨pos,le_rfl⟩))
  rintro rfl
  exact ⟨(occ _).mpr ⟨pos,le_rfl⟩,fun r v => ((occ r).mp v).2⟩

theorem fresh (a : populated w n) (p : populated w j) :
    newDate (see w n) (see w j) ↔ n<j := by
  constructor
  · rintro ⟨i,b,z⟩
    obtain ⟨v,x⟩ := (actual p (by decide)).mp b
    by_contra! u
    exact ((actual a (by decide)).mpr ⟨v,x.trans u⟩).ne' z
  intro g
  exact ⟨j,(actual p (by decide)).mpr ⟨by omega,le_rfl⟩,by simp [see,show ¬j≤n by omega]⟩

theorem signal (a : populated w n) (p : populated w j) (pos : 1≤j) :
    fire (see w n) (see w j) ↔ n<j ∧ visible j := by
  rw [fire,fresh a p]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,tip,h⟩ r f ⟨v,x,l,z⟩
    rw [(latest p pos).mp tip] at h
    exact h _ _ ((actual p v).mpr ⟨x,l⟩) v z
  intro g
  refine ⟨j,(latest p pos).mpr rfl,?_⟩
  intro r f y v z
  obtain ⟨x,l⟩ := (actual p v).mp y
  exact g r f ⟨v,x,l,z⟩

end Lever
