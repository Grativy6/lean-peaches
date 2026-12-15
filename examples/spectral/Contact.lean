import Mathlib.Tactic

/-!
The overlap calculation and algebra behind the last sign.
The inputs to this file are explicit. It does not construct Fontaine's ring or
prove an adelic height inequality. See README.md for the bridge to §2.2.
-/

namespace Peaches.Contact

/-- Two families have the same readings on the shared block and on each
one-sided extension. If each cross increment lies in [0,c], the possible
totals are separated by at most c. Values may be negative. -/
theorem diameter {base left right total₁ total₂ c : ℝ}
    (a : 0 ≤ total₁ - left - right + base)
    (b : total₁ - left - right + base ≤ c)
    (d : 0 ≤ total₂ - left - right + base)
    (e : total₂ - left - right + base ≤ c) :
    |total₁ - total₂| ≤ c := by
  rw [abs_le]
  constructor <;> linarith

/-- Each new layer in the right block pays at most the contacts with the
left-only block. Arbitrary common earlier conditions are already in base. -/
theorem overlap {ι : Type*} (s : Finset ι) (solo shared charge : ι → ℝ)
    (base left right total : ℝ)
    (hs : right - base = ∑ i ∈ s, solo i)
    (ht : total - left = ∑ i ∈ s, shared i)
    (h : ∀ i ∈ s, solo i ≤ shared i ∧ shared i ≤ solo i + charge i) :
    0 ≤ total - left - right + base ∧
    total - left - right + base ≤ ∑ i ∈ s, charge i := by
  have lo := Finset.sum_le_sum (s := s) fun i hi => (h i hi).1
  have up := Finset.sum_le_sum (s := s) fun i hi => (h i hi).2
  rw [Finset.sum_add_distrib] at up
  constructor <;> linarith

section Algebra
variable {A R : Type*} [CommRing A] [CommRing R]
variable (ev : ℕ → A →+* R) (z : ℕ → A) (p : ℕ)

/-- Successive evaluation kernels have one unit of contact.
On any increasing list of k+1 slots, prescribed values congruent to
one common lift modulo p^k can be interpolated integrally. -/
theorem interpolate (onto : ∀ i, Function.Surjective (ev i))
    (vanish : ∀ i, ev i (z i) = 0)
    (touch : ∀ i j, i < j → ∃ u : Rˣ, ev j (z i) = p * (u : R))
    (k : ℕ) (b : ℕ → R) :
    ∃ F : A, ∀ i ≤ k, ev i F = (p : R)^k * b i := by
  induction k generalizing ev z b with
  | zero =>
    obtain ⟨x,hx⟩ := onto 0 (b 0)
    refine ⟨x, ?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simpa using hx
  | succ k ih =>
    obtain ⟨x,hx⟩ := onto 0 (b 0)
    choose u hu using fun i : ℕ => touch 0 (i+1) (Nat.succ_pos i)
    obtain ⟨G,hG⟩ := ih (fun i => ev (i+1)) (fun i => z (i+1))
      (fun i => onto _) (fun i => vanish _)
      (fun i j h => touch _ _ (Nat.succ_lt_succ h))
      (fun i => (↑(u i)⁻¹ : R) * (b (i+1) - ev (i+1) x))
    refine ⟨(p : A)^(k+1) * x + z 0 * G, ?_⟩
    intro i hi
    cases i with
    | zero => simp [vanish, hx]
    | succ i =>
      have hg : ev (i+1) G = (p : R)^k *
          ((↑(u i)⁻¹ : R) * (b (i+1) - ev (i+1) x)) := hG i (Nat.le_of_succ_le_succ hi)
      rw [map_add, map_mul, map_pow, map_natCast, map_mul, hu i, hg]
      have hunit : (u i : R) * ↑(u i)⁻¹ = 1 := Units.mul_inv _
      linear_combination ((p : R)^(k+1) * (b (i+1) - ev (i+1) x)) * hunit

variable [IsDomain R]

/-- Earlier zero observations cut out precisely the product of their kernels. -/
theorem zeros (kernel : ∀ i a, ev i a = 0 ↔ z i ∣ a)
    (sep : ∀ i j, i < j → ev j (z i) ≠ 0)
    (r : ℕ) (a : A) :
    (∀ i < r, ev i a = 0) ↔ (∏ i ∈ Finset.range r, z i) ∣ a := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ]
    constructor
    · intro h
      obtain ⟨b,hb⟩ := ih.mp (fun i hi => h i (by omega))
      have hh := h r (by omega)
      rw [hb, map_mul, map_prod] at hh
      have nz : (∏ i ∈ Finset.range r, ev r (z i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i hi => sep i r (Finset.mem_range.mp hi)
      obtain ⟨c,hc⟩ := (kernel r b).mp ((mul_eq_zero.mp hh).resolve_left nz)
      exact ⟨c, by rw [hb,hc,mul_assoc]⟩
    · intro h i hi
      apply (kernel i a).mpr
      apply dvd_trans _ h
      by_cases eq : i = r
      · subst i
        exact dvd_mul_left _ _
      · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem z (Finset.mem_range.mpr (by omega))) _

omit [IsDomain R] in
/-- The image of the product of r earlier kernels is p^r times a unit. -/
theorem product_contact
    (touch : ∀ i j, i < j → ∃ u : Rˣ, ev j (z i) = p * (u : R))
    (r j : ℕ) (hr : r ≤ j) :
    ∃ u : Rˣ, ev j (∏ i ∈ Finset.range r, z i) = (p : R)^r * (u : R) := by
  induction r with
  | zero => exact ⟨1, by simp⟩
  | succ r ih =>
    obtain ⟨u,hu⟩ := ih (by omega)
    obtain ⟨v,hv⟩ := touch r j hr
    exact ⟨u*v, by rw [Finset.prod_range_succ,map_mul,hu,hv,pow_succ,Units.val_mul]; ring⟩

/-- After a common shear through F, the first r slopes vanish.
The last layer sees exactly p^r R + δR. This equality of images
also records attainability, including the case of exact cancellation. -/
theorem last_image
    (onto : ∀ i, Function.Surjective (ev i))
    (kernel : ∀ i a, ev i a = 0 ↔ z i ∣ a)
    (sep : ∀ i j, i < j → ev j (z i) ≠ 0)
    (touch : ∀ i j, i < j → ∃ u : Rˣ, ev j (z i) = p * (u : R))
    (r j : ℕ) (hr : r ≤ j) (F : A) (δ y : R) :
    (∃ a b : A, (∀ i < r, ev i a + ev i F * ev i b = 0) ∧
       ev j a + (ev j F + δ) * ev j b = y) ↔
    ∃ v w : R, (p : R)^r * v + δ*w = y := by
  obtain ⟨u,hu⟩ := product_contact ev z p touch r j hr
  constructor
  · rintro ⟨a,b,ha,hb⟩
    obtain ⟨c,hc⟩ := (zeros ev z kernel sep r (a + F*b)).mp
      (fun i hi => by rw [map_add,map_mul,ha i hi])
    refine ⟨↑u * ev j c, ev j b, ?_⟩
    have h := congrArg (ev j) hc
    rw [map_add,map_mul,map_mul,hu] at h
    linear_combination hb - h
  · rintro ⟨v,w,hw⟩
    obtain ⟨c,hc⟩ := onto j (↑u⁻¹ * v)
    obtain ⟨b,hb⟩ := onto j w
    refine ⟨(∏ i ∈ Finset.range r, z i) * c - F*b, b, ?_, ?_⟩
    · intro i hi
      rw [← map_mul, ← map_add, sub_add_cancel]
      exact (zeros ev z kernel sep r _).mpr (dvd_mul_right _ _) i hi
    · rw [map_sub,map_mul,map_mul,hu,hc,hb,← mul_assoc, mul_assoc ((p : R)^r),
          Units.mul_inv,mul_one]
      linear_combination hw

omit [IsDomain R] in
/-- Full alignment keeps all r factors. -/
theorem aligned (r : ℕ) (y : R) :
    (∃ v w : R, (p : R)^r * v + 0*w = y) ↔ (p : R)^r ∣ y := by
  simp [dvd_def,eq_comm]

omit [IsDomain R] in
/-- If the slope changes at depth d, exactly min(r,d) factors remain. -/
theorem tilted (r d : ℕ) (u : Rˣ) (y : R) :
    (∃ v w : R, (p : R)^r * v + ((p : R)^d * ↑u)*w = y) ↔
      (p : R)^min r d ∣ y := by
  constructor
  · rintro ⟨v,w,rfl⟩
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_left r d)) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right r d)) _) _)
  · rintro ⟨a,rfl⟩
    rcases le_total r d with le|le
    · exact ⟨a,0,by simp [min_eq_left le]⟩
    · refine ⟨0,↑u⁻¹*a,?_⟩
      rw [min_eq_right le,mul_zero,zero_add,← mul_assoc,mul_assoc ((p : R)^d),
          Units.mul_inv,mul_one]

omit [IsDomain R] in
/-- Output y is attainable on a test of slope t after earlier rows vanished. -/
def attainable (s : ℕ → R) (r k : ℕ) (t y : R) : Prop :=
  ∃ a b : A, (∀ i < r, ev i a + s i * ev i b = 0) ∧ ev k a + t * ev k b = y

/-- One set of k+1 evaluation maps. The aligned slopes agree with a single
lift x modulo p^k. The last one can instead be moved by p^d times a unit.
For each prefix length r, these are the *actual output ideals*. Reindex the
slots in increasing order for a non-contiguous subset of earlier rows. -/
theorem two_profiles
    (onto : ∀ i, Function.Surjective (ev i))
    (kernel : ∀ i a, ev i a = 0 ↔ z i ∣ a)
    (sep : ∀ i j, i < j → ev j (z i) ≠ 0)
    (touch : ∀ i j, i < j → ∃ u : Rˣ, ev j (z i) = p * (u : R))
    (k d : ℕ) (x : A) (s : ℕ → R) (u : Rˣ)
    (close : ∀ i ≤ k, (p : R)^k ∣ s i - ev i x) (r : ℕ) (hr : r ≤ k) (y : R) :
    (attainable ev s r k (s k) y ↔ (p : R)^r ∣ y) ∧
    (attainable ev s r k (s k + (p : R)^d * ↑u) y ↔ (p : R)^min r d ∣ y) := by
  have pick (i : ℕ) : ∃ b : R, i ≤ k → s i - ev i x = (p : R)^k * b := by
    by_cases hi : i ≤ k
    · obtain ⟨b,hb⟩ := close i hi
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose b hb using pick
  obtain ⟨G,hG⟩ := interpolate ev z p onto
    (fun i => (kernel i _).mpr (dvd_refl _)) touch k b
  have matchF (i : ℕ) (hi : i ≤ k) : ev i (x+G) = s i := by
    rw [map_add,hG i hi,← hb i hi]
    abel
  have img (δ : R) : attainable ev s r k (s k + δ) y ↔
      ∃ v w : R, (p : R)^r * v + δ*w = y := by
    rw [← last_image ev z p onto kernel sep touch r k hr (x+G) δ y]
    unfold attainable
    simp only [matchF k le_rfl]
    apply exists_congr
    intro a
    apply exists_congr
    intro c
    apply and_congr_left
    intro _
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [matchF i (by omega)]
  exact ⟨by simpa using (img 0).trans (aligned p r y),
         (img _).trans (tilted p r d u y)⟩

end Algebra

/-- All smaller reports agree while one unit separates the full reports. -/
theorem one_unit {k : ℕ} (pos : 0 < k) :
    (∀ r < k, min r (k-1) = r) ∧ min k (k-1) + 1 = k := by
  constructor
  · intro r hr
    exact min_eq_left (by omega)
  · omega

/-- Scaled by 17² / log 17 per unit of base mass. -/
theorem seventeen : 17 + min 2 (2-1) = 18 ∧ 17 + 2 = (19 : ℕ) := by decide
end Peaches.Contact
