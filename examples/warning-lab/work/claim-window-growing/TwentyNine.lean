import Joint

namespace Window.Growing
open Window.K Window.Warning Window.Meters

def bad (t : ℕ) := (List.range 29).all (fun r => (along r 24).2%29 != 2^t%29)

theorem bad_three : bad 25=true ∧ bad 26=true ∧ bad 27=true := by decide +kernel

theorem excludes (b : ℕ) (a : bad b=true) : ¬Attainable 24 29 b := by
  intro h
  obtain ⟨r,lo,p⟩ := (finite_test (by decide : Odd 29)).mp h
  rw [show cycle 24 29=29 by decide +kernel] at lo
  have q := List.all_eq_true.mp a r (List.mem_range.mpr lo)
  rw [along_exact] at q
  change ways r 24%29=2^b%29 at p
  simp [p] at q

theorem period29 : 2^28 ≡ 1 [MOD 29] := by decide +kernel

theorem attainable29 (b : ℕ) : Attainable 24 29 b ↔ b%28≤24 := by
  have e := same_cycle period29 (Nat.mod_modEq b 28)
  rw [←periodic_exponents e]
  constructor
  · intro a
    by_contra! big
    exact excludes _ (by
      rcases (by omega : b%28=25 ∨ b%28=26 ∨ b%28=27) with h|h|h
      · rw [h];exact bad_three.1
      · rw [h];exact bad_three.2.1
      · rw [h];exact bad_three.2.2) a
  · intro le
    exact ⟨b%28,by rw [saturated _ _ le]⟩

theorem four_iff (b : ℕ) : Attainable 24 four b ↔ b%28≤24 := by
  unfold four
  rw [joint three_odd (by decide) (by decide +kernel) (by decide +kernel),
    and_iff_right (three_ways (by decide) (by decide) b),attainable29]

-- This exclusion applies to true hits, independently of all width bounds.
theorem hit24 {n b : ℕ} (eq : ways n 24=2^b) : b%28≤24 :=
  (attainable29 b).mp ⟨n,by rw [eq]⟩

theorem shift29 {n : ℕ} (h : Extra n 24) : (ways n 24).log2%28≤24 := by
  obtain ⟨_,b,e⟩ := (power_iff _ _).mp h
  rw [e,Nat.log2_two_pow]
  exact hit24 e

theorem finite_stride :
    ∀ i : Fin 28, ¬ 4∣i.val → ¬ 7∣i.val → ∃ j : Fin 28, 24<(i.val*j.val)%28 := by
  decide +kernel

theorem clean_steps (t : ℕ) : (∀ b, t∣b → b%28≤24) ↔ 4∣t ∨ 7∣t := by
  constructor
  · intro a
    by_contra! bad
    have v : ¬4∣t%28 := by omega
    have w : ¬7∣t%28 := by omega
    obtain ⟨j,h⟩ := finite_stride ⟨t%28,by omega⟩ v w
    have le := a (t*j.val) (dvd_mul_right _ _)
    exact h.not_ge (by change (t%28*j.val)%28≤24; rwa [Nat.mod_mul_mod])
  · rintro (a|a) b h
    · have := dvd_trans a h;omega
    · have := dvd_trans a h;omega

theorem exact_four_rate {t a h : ℕ} (pt : 0<t) (ph : 0<h) :
    Always 24 four t a h ↔ a*24≤h ∧ (4∣t ∨ 7∣t) := by
  rw [valid_rate (by decide) four_odd pt ph,←clean_steps]
  simp only [four_iff]

theorem three_price : charge 24 three=59 := by decide +kernel
theorem four_price : charge 24 four=64 := by decide +kernel

theorem at_three {b W : ℕ} (room : W+59≤b/24) : Covers 24 three b W :=
  (low_budget (by decide) three_odd (by rwa [three_price])).mpr
    (three_ways (by decide) (by decide) b)

theorem at_four {b W : ℕ} (room : W+64≤b/24) :
    Covers 24 four b W ↔ b%28≤24 := by
  rw [low_budget (by decide) four_odd (by rwa [four_price]),four_iff]

end Window.Growing
