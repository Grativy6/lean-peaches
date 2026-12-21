import PaceTrial
import Mathlib.Data.Nat.Prime.Infinite

/- Interpret the event test arithmetically, only after the direct
   proof. m is the *new* count. A silent change is possible exactly
   when m fits whole repeated intervals into the elapsed time. -/
namespace PaceMeaning
open Pace PaceTrial
variable {t n f r : ℕ}

theorem unchanged (q : f*(t+1)=(f+1)*r) : f+1 ∣ t+1 := by
  have v : f+1 ∣ f*(t+1) := ⟨r,q⟩
  have u := Nat.dvd_sub (dvd_mul_right (f+1) (t+1)) v
  rwa [Nat.succ_mul,Nat.add_sub_cancel_left] at u

theorem witness (l : 0<f) (u : f<t) (d : f+1∣t+1) :
    ∃ r, armed t r f ∧ f*(t+1)=(f+1)*r := by
  obtain ⟨z,h⟩ := d
  have g : 1≤z := by
    by_contra! e
    rw [show z=0 by omega,Nat.mul_zero] at h
    omega
  have v : f≤f*z := Nat.le_mul_of_pos_right f g
  have w := h
  rw [Nat.succ_mul] at w
  exact ⟨f*z,⟨l,v,by omega,u⟩,by rw [h];ring⟩

theorem count_test (l : 0<f) (u : f<t) :
    (∃ r, armed t r f ∧ rate r f=rate (t+1) (f+1)) ↔ f+1∣t+1 := by
  constructor
  · rintro ⟨r,h,e⟩
    exact unchanged ((equal h).mp e)
  intro d
  obtain ⟨r,h,e⟩ := witness l u d
  exact ⟨r,h,(equal h).mpr e⟩

theorem criterion (l : 1≤t) : visible t ↔ Nat.Prime (t+1) := by
  constructor
  · intro h
    apply Nat.prime_def_lt'.mpr
    refine ⟨by omega,?_⟩
    intro m p q d
    cases m with
    | zero => omega
    | succ f =>
      obtain ⟨r,a,e⟩ := witness (by omega) (by omega) d
      exact h r f a e
  intro g r f a e
  have p := a.1
  have q := a.2.2.2
  exact (Nat.prime_def_lt'.mp g).2 _ (by omega) (by omega) (unchanged e)

theorem first_iff (pos : 0<n) :
    first n t ↔ n+1<t+1 ∧ Nat.Prime (t+1) ∧
      ∀ h, n+1<h → Nat.Prime h → t+1≤h := by
  constructor
  · rintro ⟨a,b,g⟩
    have l := available.mp a
    refine ⟨by omega,(criterion (by omega)).mp b,?_⟩
    intro h u p
    cases h with
    | zero => omega
    | succ j =>
      exact Nat.succ_le_succ (g j (available.mpr (by omega)) ((criterion (by omega)).mpr p))
  rintro ⟨a,b,g⟩
  refine ⟨available.mpr (by omega),(criterion (by omega)).mpr b,?_⟩
  intro j v u
  have l := available.mp v
  exact Nat.le_of_succ_le_succ (g _ (by omega) ((criterion (by omega)).mp u))

theorem exists_unique (pos : 0<n) : ∃! t, first n t := by
  have some : ∃ t, n<t ∧ Nat.Prime (t+1) := by
    obtain ⟨j,l,p⟩ := Nat.exists_infinite_primes (n+2)
    cases j with
    | zero => omega
    | succ j => exact ⟨j,by omega,p⟩
  have h := Nat.find_spec some
  have g : first n (Nat.find some) := by
    refine ⟨available.mpr (by omega),(criterion (by omega)).mpr h.2,?_⟩
    intro j e z
    have l := available.mp e
    exact Nat.find_min' some ⟨l.1,(criterion (by omega)).mp z⟩
  exact ⟨_,g,fun t b => le_antisymm (b.2.2 _ g.1 g.2.1) (g.2.2 _ b.1 b.2.1)⟩

end PaceMeaning
