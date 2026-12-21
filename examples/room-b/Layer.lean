import Plan

/- Sum one transfer for each distinct occupied clock cell. Each
   parent belongs to precisely one such cell. Every discrepancy
   is invisible to the displayed clocks at every future length. -/
noncomputable section
namespace Layer
open GapWord Pattern Masks Quota Pairing Finset Bundle
variable {n : ℕ} {z : Word} {S : Finset Word} {x : Word → ℝ}

def cells (n : ℕ) := (words n).image group

def rep (S : Finset Word) := if h : S.Nonempty then Classical.choose h else []

theorem own (a : S∈cells n) : rep S∈S ∧ (rep S).length=n ∧ group (rep S)=S := by
  obtain ⟨u,h,rfl⟩ := mem_image.mp a
  have live : (group u).Nonempty := ⟨u,inside u⟩
  have el : rep (group u)∈group u := by
    unfold rep
    rw [dite_eq_left live]
    exact Classical.choose_spec live
  exact ⟨el,(belongs el).1.trans ((membership _ _).mp h),same el⟩

def balanced (n : ℕ) (x : Word → ℝ) :=
  ∀ z : Word, z.length=n → valid (group z) x

def delta (n : ℕ) (x : Word → ℝ) (u : Word) :=
  ∑ S∈cells n, shift (rep S) x u

theorem untouched (u : Word) (l : u.length≤n) : delta n x u=0 := by
  refine sum_eq_zero fun S a => ?_
  exact past _ _ _ (l.trans_eq (own a).2.1.symm)

theorem step (h : balanced n x) (u : Word) (d : Bool) :
    delta n x (d::u)=delta n x u+Tilt.sign d*(if u.length=n then 1-x u else 0) := by
  have per (S : Finset Word) (a : S∈cells n) :
      shift (rep S) x (d::u) =
        shift (rep S) x u + Tilt.sign d*(if group u=S then 1-x u else 0) := by
    have eq : u∈group (rep S) ↔ group u=S := by
      rw [(own a).2.2]
      constructor
      · intro q
        rw [← (own a).2.2] at q
        exact (same q).trans (own a).2.2
      intro q
      rw [← q];exact inside _
    rw [Bundle.step (h _ (own a).2.1),if_congr eq rfl rfl]
  have found : group u∈cells n ↔ u.length=n := by
    constructor
    · intro g
      have e := inside u
      have p := (own g).2.2
      have inCell : u∈group (rep (group u)) := by rwa [p]
      exact (belongs inCell).1.trans (own g).2.1
    intro g
    exact mem_image_of_mem _ ((membership _ _).mpr g)
  unfold delta
  rw [sum_congr rfl per,sum_add_distrib,← mul_sum,sum_ite_eq,if_congr found rfl rfl]

theorem bound (h : balanced n x) (u : Word) :
    delta n x u = -1 ∨ delta n x u=0 ∨ delta n x u=1 := by
  induction u with
  | nil => exact .inr (.inl (untouched _ (Nat.zero_le _)))
  | cons d u ih =>
    rw [step h]
    by_cases l : u.length=n
    · rw [ite_eq_left l,untouched u l.le]
      cases d <;> rcases (h _ l).1 u (inside u) with e|e|e <;> rw [e] <;> norm_num [Tilt.sign]
    simpa only [ite_eq_right l,mul_zero,add_zero] using ih

theorem invisible (n : ℕ) (x : Word → ℝ) (m r f : ℕ) (l : r≤m) :
    (∑ u ∈ fibre m r f, delta n x u)=0 := by
  unfold delta
  rw [sum_comm]
  exact sum_eq_zero fun S _ => unseen (rep S) x _ _ _ l

end Layer
