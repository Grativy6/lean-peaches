import Octagon

/- Stress tests and the explicit insertion of the three length definitions.
   The comparison interval alone uses the measured low-energy value. -/
noncomputable section
namespace EnergyChecks
open Ledger Octagon Real ClosingRing

/-- The length substitutions use K/E, H/E, H²/(K E). The target q
    has been identified with the coupling by the choice of endpoints. -/
theorem scales {K H E : ℝ} (hk : 0<K) (hh : 0<H) (he : 0<E) :
    let r := K/E
    let l := H/E
    let R := H^2/(K*E)
    let g := K/H
    r/l = g ∧ l/R = g ∧ r = g^2 * R ∧ r = g*l := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp

theorem shell_to_receiver {K H E : ℝ} (hk : 0<K) (hh : 0<H) (he : 0<E) :
    let r := K/E
    let R := H^2/(K*E)
    work (1/2) K r R / quantum H R = bank (K/H) := by
  dsimp
  rw [conversion hh (by positivity) (by positivity), (scales hk hh he).2.2.1,
    scale_free (by positivity) (by positivity), linked (by positivity)]

/-- Every fixed positive field budget and fixed charge give a positive
    minimum radius. This calculation uses division only at positive radii. -/
theorem no_point {A K E : ℝ} (a : 0<A) (k : 0<K) (e : 0<E) :
    ∃ rmin : ℝ, 0<rmin ∧ ∀ r : ℝ, 0<r → r<rmin → E < fieldEnergy A K r := by
  refine ⟨A*K/E,by positivity,?_⟩
  intro r hr hl
  exact lt_of_not_ge (fun h => (not_le.mpr hl) ((finite_source hr e).mp h))

theorem early_stages {q R : ℝ} (lo : 0<q) (hr : 0<R) :
    units (1/2) q (q^2*R) (q*R) < 1/2 ∧ units (1/2) q (q*R) R < 1/2 := by
  obtain ⟨h,k⟩ := separate lo hr
  rw [h,k]
  constructor <;> linarith

theorem bank_strict {q t : ℝ} (h : 0<q) (e : q<t) : bank t < bank q := by
  have ht := h.trans e
  rw [bank,bank,div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr e) (show 0 < 1+t*q by positivity)]

/-- Spending the whole budget on n units is a new equality. -/
theorem unit_count {q n : ℝ} (lo : 0<q) (hn : 0<n) :
    bank q = n ↔ q = √(n^2+1) - n := by
  have hs := Real.sq_sqrt (show 0 ≤ n^2+1 by positivity)
  have hp := Real.sqrt_nonneg (n^2+1)
  rw [bank,div_eq_iff (by positivity : 2*q ≠ 0)]
  constructor
  · intro h
    have e : (q+n)^2 = (√(n^2+1))^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e <;> linarith
  · rintro rfl
    nlinarith

/-- A free transfer fraction can fit every affordable q. -/
theorem transfer {q n η : ℝ} (hq : 0<q) (ht : q<1) :
    η * bank q = n ↔ η = n * tan (angle q) := by
  rw [← eq_div_iff (bill_positive hq ht).ne', cotangent, div_inv_eq_mul]

theorem tune_one {q : ℝ} (lo : 0<q) (hi : q≤oct) :
    ∃! η : ℝ, 0<η ∧ η≤1 ∧ η * bank q = 1 := by
  have h := (enough_iff lo).mpr hi
  have p : 0 < bank q := lt_of_lt_of_le zero_lt_one h
  refine ⟨1/bank q,⟨by positivity,(div_le_iff₀ p).mpr (by simpa),
    div_mul_cancel₀ _ p.ne'⟩,?_⟩
  exact fun y hy => (eq_div_iff p.ne').mpr hy.2.2

/-- Under full conversion, no fixed profile with A at least 1/2 can
    spend everything on a single unit at any cut smaller than the octagon. -/
theorem excess {q A s : ℝ} (lo : 0<q) (hi : q<oct) (hA : 1/2 ≤ A) (hs : s ≤ 1) :
    s < atCut A q q := by
  have h := bank_strict lo hi
  rw [(full_iff inside.1).mpr rfl] at h
  rw [shape_scale lo]
  nlinarith

/-- A ball of uniform volume charge gives a different one-unit answer. -/
theorem ball {q : ℝ} (lo : 0<q) :
    atCut (3/5) q q = 1 ↔ q = (√61-5)/6 := by
  rw [shape_scale lo]
  have step : 2*(3/5)*bank q = 1 ↔ bank q = 5/6 := by
    constructor <;> intro h <;> linarith
  rw [step,unit_count lo (by norm_num)]
  have e : √((5/6:ℝ)^2+1) = √61/6 := by
    rw [show (5/6:ℝ)^2+1 = 61/6^2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)]
  rw [e]
  ring_nf

/-- At fixed K, H and radius R, an independently variable core can always
    be chosen to spend the entire budget, even with efficiency one. -/
theorem adjustable_core {g R : ℝ} (hg : 0<g) (hr : 0<R) :
    ∃ r : ℝ, 0<r ∧ r<R ∧ units (1/2) g r R=1 := by
  refine ⟨g*R/(g+2),by positivity,?_,?_⟩
  · rw [div_lt_iff₀ (by positivity : 0<g+2)]
    linarith
  · rw [exact_price hg (by positivity)]
    field_simp

/-- A full priced budget at the three standard length scales. The
    inequality K < H keeps the expansion on the intended open arc. -/
theorem pay_in_full {K H E : ℝ} (hk : 0<K) (he : 0<E) (hkh : K<H) :
    let r := K/E
    let R := H^2/(K*E)
    fieldEnergy (1/2) K r = fieldEnergy (1/2) K R + quantum H R ↔ K/H = oct := by
  have hh := hk.trans hkh
  have hq := div_pos hk hh
  have hp : 0 < quantum H (H^2/(K*E)) := div_pos hh (by positivity)
  dsimp
  rw [← full_iff hq, ← shell_to_receiver hk hh he, div_eq_iff hp.ne', one_mul, work]
  constructor <;> intro h <;> linarith

/-- The balance admits a positive remainder throughout the interior
    of the affordable interval. Exact payment is the boundary. -/
theorem strict_room {q : ℝ} (lo : 0<q) (hi : q<oct) :
    ∃ left : ℝ, 0 < left ∧ bank q = 1+left := by
  have h := bank_strict lo hi
  rw [(full_iff inside.1).mpr rfl] at h
  exact ⟨bank q-1, by linarith, by ring⟩

/-- Input only here: CODATA 2022 center plus or minus one quoted
    standard uncertainty, treated as a comparison interval. -/
theorem comparison {q : ℝ} (a : 0.0072973525632 ≤ q) (b : q ≤ 0.0072973525654) :
    68 < bank q ∧ bank q < 69 ∧
    (∀ n : ℕ, bank q ≠ n) ∧
    (∀ η : ℝ, η * bank q = 1 → 0.01459 < η ∧ η < 0.01460) := by
  have hq : 0 < q := by linarith
  have l : 68.51 < bank q := by
    rw [bank,lt_div_iff₀ (by positivity)]
    nlinarith
  have u : bank q < 68.52 := by
    rw [bank,div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨by linarith,by linarith,?_,?_⟩
  · intro n he
    have l' : (68:ℝ) < n := by linarith
    have u' : (n:ℝ) < 69 := by linarith
    have ln : 68<n := by exact_mod_cast l'
    have un : n<69 := by exact_mod_cast u'
    omega
  · intro η he
    have e : η = 1 / bank q := (eq_div_iff (by linarith : bank q ≠ 0)).mpr he
    rw [e, lt_div_iff₀ (by linarith : 0<bank q), div_lt_iff₀ (by linarith : 0<bank q)]
    constructor <;> linarith

end EnergyChecks
