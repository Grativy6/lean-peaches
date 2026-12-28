import Contact

/-! Exact images for a fixed block. The assumptions describe the evaluation maps,
not a supplied list of pivot values. -/
namespace LastSign
open Peaches.Contact

structure Frame (p : ℕ) where
  A : Type
  R : Type
  [src : CommRing A]
  [tgt : CommRing R]
  [domain : IsDomain R]
  ev : ℕ → A →+* R
  z : ℕ → A
  onto : ∀ i,Function.Surjective (ev i)
  kernel : ∀ i a, ev i a = 0 ↔ z i ∣ a
  touch : ∀ i j, i < j → ∃ u : Rˣ,ev j (z i) = (p : R) * ↑u
  nz : (p : R) ≠ 0
  nonunit : ¬ IsUnit (p : R)

attribute [instance] Frame.src Frame.tgt Frame.domain
namespace Frame
variable {p : ℕ} (X : Frame p)

def twoUnit := IsUnit (2 : X.R)
def values (r d : ℕ) (c : ℕ → X.R) (i : ℕ) := (p:X.R)^d + (p:X.R)^r * c i
def sees (r d : ℕ) (c : ℕ → X.R) (t y : X.R) :=
  attainable X.ev (X.values r d c) r r t y

def positive (r d n : ℕ) :=
  ∀ c y,X.sees r d c ((p : X.R)^d) y ↔ (p : X.R)^n ∣ y
def negative (r d n : ℕ) :=
  ∀ c y,X.sees r d c (-((p : X.R)^d)) y ↔ (p : X.R)^n ∣ y
def earlier (r d n : ℕ) :=
  ∀ c y,X.sees r d c (X.values r d c r) y ↔ (p : X.R)^n ∣ y

theorem distinct (n : ℕ) : ¬ (p:X.R)^(n+1) ∣ (p:X.R)^n := by
  rintro ⟨b,eq⟩
  rw [pow_succ,mul_assoc] at eq
  exact X.nonunit (isUnit_iff_exists_inv.mpr ⟨b,mul_left_cancel₀ (pow_ne_zero n X.nz)
    (eq.symm.trans (mul_one _).symm)⟩)

theorem sep (i j : ℕ) (h : i < j) : X.ev j (X.z i) ≠ 0 := by
  obtain ⟨u,hu⟩ := X.touch i j h
  rw [hu]
  exact mul_ne_zero X.nz u.ne_zero

theorem apply_profiles (r d a : ℕ) (c : ℕ → X.R) (u : X.Rˣ) (y : X.R) :
    (X.sees r d c (X.values r d c r) y ↔ (p:X.R)^r ∣ y) ∧
    (X.sees r d c (X.values r d c r + (p:X.R)^a * ↑u) y ↔ (p:X.R)^min r a ∣ y) := by
  have close (i : ℕ) (_ : i ≤ r) :
      (p:X.R)^r ∣ X.values r d c i - X.ev i ((p:X.A)^d) := by
    rw [map_pow,map_natCast,values,add_sub_cancel_left]
    exact dvd_mul_right _ _
  exact two_profiles X.ev X.z p X.onto X.kernel X.sep X.touch
    r a ((p:X.A)^d) (X.values r d c) u close r le_rfl y

-- Only the earlier tests are used as constraints.
theorem prior (r d : ℕ) (c : ℕ → X.R) (t y : X.R) :
    X.sees r d (fun i => if i<r then c i else 0) t y ↔ X.sees r d c t y := by
  unfold sees attainable
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [values,values,ite_eq_left hi]

theorem previous (r d : ℕ) : X.earlier r d r :=
  fun c y => (X.apply_profiles r d 0 c 1 y).1

theorem plus (r d : ℕ) : X.positive r d r := by
  intro c y
  rw [←X.prior]
  have h := X.previous r d (fun i => if i<r then c i else 0) y
  simpa [values] using h

theorem minus (hu : X.twoUnit) (r d : ℕ) : X.negative r d (min r d) := by
  intro c y
  rw [←X.prior]
  obtain ⟨u,he⟩ := IsUnit.neg (show IsUnit (2:X.R) from hu)
  let c' := fun i => if i<r then c i else 0
  have h := (X.apply_profiles r d d c' u y).2
  have eq : X.values r d c' r + (p:X.R)^d * ↑u = -((p:X.R)^d) := by
    rw [he]
    simp [values,c']
    ring
  rw [eq] at h
  exact h

theorem binary (Y : Frame 2) (r d : ℕ) : Y.negative r d (min r (d+1)) := by
  intro c y
  rw [←Y.prior]
  let c' := fun i => if i<r then c i else 0
  have h := (Y.apply_profiles r d (d+1) c' (-1) y).2
  have eq : Y.values r d c' r + (2:Y.R)^(d+1) * ↑(-1:Y.Rˣ) = -((2:Y.R)^d) := by
    simp [values,c',pow_succ]
    ring
  norm_num at h eq ⊢
  rw [eq] at h
  exact h
end Frame
end LastSign
