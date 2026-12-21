import Power

noncomputable section
namespace Limit
open Leaky ExamplePrice Power

theorem grow {r : ℝ} (h : valid r) (n : ℕ) : series r n ≤ series r (n+1) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    change r*series r n+1 ≤ r*series r (n+1)+1
    linarith [mul_le_mul_of_nonneg_left ih h.1]

theorem reaches {r M : ℝ} (hr : valid r) (reach : (1-r)*M < 1) :
    ∃ n : ℕ, M ≤ series r n := by
  let e := 1-(1-r)*M
  have pe : 0<e := by unfold e; linarith
  by_contra! h
  have g (n : ℕ) : (n:ℝ)*e ≤ series r n := by
    induction n with
    | zero => simp [series]
    | succ n ih =>
      rw [series, Nat.cast_succ]
      have c : series r n + e ≤ r*series r n+1 := by
        unfold e
        nlinarith [h n,hr.2]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (M/e)
  exact (h n).not_ge (((div_lt_iff₀ pe).mp hn).le.trans (g n))

/-- A sufficient test in terms of a target geometric sum M.
    If payouts first diverge, the earlier mismatch lemma replaces it. -/
theorem guaranteed {r M : ℝ} (hr : valid r) (p : 0.4 ≤ r) (m : 0<M)
    (reach : (1-r)*M < 1) (enough : 4*noise ≤ r*(68*unitPrice)*M*(delta*M)^2) :
    Ever r r := by
  obtain ⟨n,h⟩ := reaches hr reach
  by_contra bad
  have poor : Poor r r (n+1) := fun j _ g => bad ⟨j,g⟩
  have g := balance_gap _ (poor_same hr p poor)
  have d : 0<delta := by linarith [delta_bounds.1]
  have u : 0<unitPrice := by linarith [currency.1]
  have e : r*(68*unitPrice)*M ≤ funds r r n :=
    (mul_le_mul_of_nonneg_left h (mul_nonneg hr.1 (by positivity))).trans (cash_lower hr.1 r n)
  have s : delta*M ≤ gap r (n+1) := by
    rw [g]
    exact mul_le_mul_of_nonneg_left (h.trans (grow hr n)) d.le
  have f : 0 ≤ r*(68*unitPrice)*M := mul_nonneg (mul_nonneg hr.1 (by positivity)) m.le
  exact bad ⟨n, enough.trans (mul_le_mul e (pow_le_pow_left₀ (by positivity) s 2)
    (sq_nonneg _) (f.trans e))⟩

theorem through_578ppm {r : ℝ} (hr : valid r) (p : 0.999422 ≤ r) : Ever r r := by
  apply guaranteed hr (by linarith) (M:=1730) (by norm_num) (by linarith)
  have l := mul_le_mul p (show 68*0.0005974 ≤ 68*unitPrice by linarith [currency.1])
    (by norm_num) (by linarith)
  have g := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.000000020657*1730 by norm_num)
    (show 0.000000020657*1730 ≤ delta*1730 by linarith [delta_bounds.1]) 2
  have f := mul_le_mul (mul_le_mul_of_nonneg_right l (show 0 ≤ (1730:ℝ) by norm_num)) g
    (sq_nonneg _) (by
      have hu : 0<unitPrice := by linarith [currency.1]
      have rr := hr.1
      positivity)
  linarith [currency.2.2.2]

theorem quiet {r f : ℝ} (hr : valid r) (hf : 0≤f ∧ f<1)
    (stay : r+f ≤ 1) (n : ℕ) : extra r f n = 0 := by
  have c := (bounded r f hr hf n).2
  have u : r*bal r f n+f < 1 := by
    rcases hr.1.eq_or_lt with e|e
    · rw [← e, zero_mul,zero_add]; exact hf.2
    · nlinarith
  simp [extra,bonus,not_le.mpr u]

theorem must_wrap {r f : ℝ} (hr : valid r) (hf : 0≤f ∧ f<1) (leak : 1<r+f) :
    ∃ n, extra r f n ≠ 0 := by
  by_contra! bad
  have h (n : ℕ) : (n:ℝ)*(r+f-1) ≤ bal r f n := by
    induction n with
    | zero => simp [bal]
    | succ n ih =>
      have s := (bounded r f hr hf n).2
      rw [bal,step,show bonus r f (bal r f n) = 0 from bad n,Nat.cast_succ]
      nlinarith [hr.2]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(r+f-1))
  have p := (div_lt_iff₀ (by linarith : 0<r+f-1)).mp hn
  linarith [h n,(bounded r f hr hf n).2]

/-- For losses at least the smaller fractional deposit the answer is
    completely sharp. Equality with the larger deposit already blocks. -/
theorem last_edge {r : ℝ} (hr : valid r) (h : a ≤ 1-r) :
    Ever r r ↔ 1-r < b := by
  have ha : 0≤a ∧ a<1 := by constructor <;> linarith [params.1,params.2.1]
  have hb : 0≤b ∧ b<1 := by constructor <;> linarith [params.2.2.1,params.2.2.2]
  have cap : r ≤ 0.99941 := by linarith [params.1]
  constructor
  · rintro ⟨n,yes⟩
    by_contra! bad
    apply blocked hr hr cap cap n _ yes
    intro i _
    rw [quiet hr ha (by linarith),quiet hr hb (by linarith)]
  · intro l
    obtain ⟨n,d⟩ := must_wrap hr hb (by linarith)
    apply (can_iff hr hr cap cap (by linarith [params.2.2.2])).mpr
    exact ⟨n,by rw [quiet hr ha (by linarith)];exact Ne.symm d⟩

end Limit
