import Passage
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Room A. Fix the observation radius over *each* lifetime. Compare different
experiments by x = r²/a. The power and the infinite integral are RingLab's. -/
noncomputable section
namespace TwoScales
open Real RingLab Set

abbrev Scalar := ℝ
def allR (p : ℝ → Prop) := ∀ x, p x
def everyRun (p : ℝ → ℝ → ℝ → ℝ → Prop) :=
  ∀ C a ν r, 0 < a → 0 < ν → 0 < r → p C a ν r
def everyScale (p : ℝ → Prop) := ∀ x, 0 < x → p x
def everySeries (p : (ℕ → ℝ) → Prop) := ∀ s, (∀ n, 0 < s n) → p s
def fades (s : ℕ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, |s n| < ε
def measured (C a ν r w : ℝ) := passage C a ν r = w
def both (p q : Prop) := p ∧ q
def iffP (p q : Prop) := p ↔ q
def given (p q : Prop) := p → q
def eqR (a b : ℝ) := a = b
def leR (a b : ℝ) := a ≤ b
def ltR (a b : ℝ) := a < b
def mulR (a b : ℝ) := a * b
def divR (a b : ℝ) := a / b
def sq (x : ℝ) := x^2
def lo (x y : ℝ) := min x y
def zero := (0 : ℝ)
def one := (1 : ℝ)
def two := (2 : ℝ)
def three := (3 : ℝ)
def packet (x : ℝ) := (6 - four (2*x))/2
def share := 3 - 19*exp (-2)
def initial (k : ℝ) := π*k^2/8
def limitWork (C a r : ℝ) := scale C r * (6 - four (z a r))

def gain : Scalar → Scalar :=
  fun x => divR (packet x) (sq x)

def thin : Scalar → Scalar :=
  fun x => lo (sq x) (divR one (sq x))

def ceilingAt : Scalar → Scalar :=
  fun x => lo (mulR two (sq x)) (divR three (sq x))

def allowance : Scalar → Scalar → Scalar → Scalar :=
  fun E a r => mulR E (divR (mulR three (sq a)) (sq (sq r)))

def IntegralLaw : Prop :=
  everyRun (fun C a v r => allR (fun w =>
    iffP (measured C a v r w) (eqR w (limitWork C a r))))

def FixedLaw : Prop :=
  everyRun (fun C a v r => allR (fun w =>
    given (measured C a v r w)
      (both (leR zero w) (leR w (allowance (energy C a) a r)))))

def RatioLaw : Prop :=
  everyRun (fun C a v r =>
    measured C a v r (mulR (energy C a) (gain (divR (sq r) a))))

def ScaleLaw : Prop :=
  everyScale (fun x =>
    both (leR (mulR share (thin x)) (gain x))
         (leR (gain x) (ceilingAt x)))

def TouchLaw : Prop :=
  both (ltR zero share)
    (both (eqR (thin one) one) (eqR (gain one) share))

def ZoomLaw : Prop :=
  allR (fun k => everyScale (fun r => everyScale (fun v =>
    both (eqR (energy (mulR k (sq r)) (sq r)) (initial k))
         (measured (mulR k (sq r)) (sq r) v r (mulR (initial k) share)))))

def EscapeLaw : Prop :=
  everySeries (fun s =>
    iffP (fades (fun n => gain (s n))) (fades (fun n => thin (s n))))

def QuarterLaw : Prop :=
  allR (fun E => everyScale (fun a => everyScale (fun r =>
    eqR (allowance E (divR a two) r) (divR (allowance E a r) (sq two)))))

theorem integral_law : IntegralLaw := by
  intro C a v r ha hv hr w
  change passage C a v r = w ↔ w = limitWork C a r
  rw [total_passage C ha hv hr, eq_comm]
  rfl

theorem fixed_law : FixedLaw := by
  intro C a v r ha hv hr w h
  change passage C a v r = w at h
  subst w
  simpa only [both, leR, zero, allowance, mulR, divR, three, sq, ← pow_mul] using
    fixed_circle C ha hv hr

theorem ratio_law : RatioLaw := by
  intro C a v r ha hv hr
  change passage C a v r = energy C a * gain (r^2/a)
  rw [total_passage C ha hv hr]
  unfold gain divR sq packet scale energy z
  rw [← mul_div_assoc]
  field_simp
  ring

theorem packet_zero : packet 0 = 0 := by norm_num [packet, four]

theorem packet_diff (x : ℝ) : HasDerivAt packet (8*x^3*exp (-(2*x))) x := by
  have d := (four_diff (2*x)).comp x ((hasDerivAt_id' x).const_mul 2)
  exact (((hasDerivAt_const x (6:ℝ)).sub d).div_const 2).congr_deriv (by ring)

theorem difference {f d : ℝ → ℝ} (df : ∀ t, HasDerivAt f (d t) t)
    {a b : ℝ} (h : a < b) :
    ∃ c ∈ Ioo a b, f b - f a = d c * (b-a) := by
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope f d h
    (fun x _ => (df x).continuousAt.continuousWithinAt) (fun x _ => df x)
  exact ⟨c, hc, ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp hc').symm⟩

theorem packet_up {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : packet a < packet b := by
  obtain ⟨c,⟨hc,ht⟩,e⟩ := difference packet_diff h
  have h0 : 0 < c := ha.trans_lt hc
  have hb : 0 < b - a := sub_pos.mpr h
  exact sub_pos.mp (e.symm ▸ (show 0 < 8*c^3*exp (-(2*c))*(b-a) by positivity))

theorem packet_small {x : ℝ} (hx : 0 < x) : packet x ≤ 2*x^4 := by
  let f (t : ℝ) := 2*t^4 - packet t
  have df (t : ℝ) : HasDerivAt f (8*t^3*(1 - exp (-(2*t)))) t := by
    exact ((((hasDerivAt_id' t).fun_pow 4).const_mul 2).sub (packet_diff t)).congr_deriv (by ring)
  obtain ⟨c,⟨hc,_⟩,e⟩ := difference df hx
  have h1 : 0 ≤ 1 - exp (-(2*c)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hu : 0 ≤ f x - f 0 := by rw [e]; positivity
  simpa [f,packet_zero] using hu

theorem packet_large {x : ℝ} (hx : 0 < x) : packet x ≤ 3 := by
  have h : 0 ≤ four (2*x) := by unfold four; positivity
  unfold packet
  linarith

/-- Work at x ≤ 1 compared with a scaled copy of the same integral at 1. -/
theorem packet_lower {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    x^4 * packet 1 ≤ packet x := by
  let f (t : ℝ) := packet (x*t) - x^4 * packet t
  have df (t : ℝ) : HasDerivAt f
      (8*x^4*t^3*(exp (-(2*(x*t))) - exp (-(2*t)))) t := by
    have d := (packet_diff (x*t)).comp t ((hasDerivAt_id' t).const_mul x)
    exact (d.sub ((packet_diff t).const_mul (x^4))).congr_deriv (by ring)
  obtain ⟨c,⟨hc,_⟩,e⟩ := difference df (show (0:ℝ) < 1 by norm_num)
  have hl : 0 ≤ exp (-(2*(x*c))) - exp (-(2*c)) := by
    apply sub_nonneg.mpr
    apply exp_le_exp.mpr
    nlinarith
  have ht : 0 ≤ f 1 - f 0 := by rw [e]; norm_num; positivity
  simpa [f,packet_zero] using ht

theorem packet_one : packet 1 = share := by
  norm_num [packet, share, four]
  ring

theorem share_pos : 0 < share := by
  rw [← packet_one, ← packet_zero]
  exact packet_up le_rfl zero_lt_one

theorem scale_law : ScaleLaw := by
  intro x hx
  change share * min (x^2) (1/x^2) ≤ packet x / x^2 ∧
    packet x / x^2 ≤ min (2*x^2) (3/x^2)
  have hx2 := pow_pos hx 2
  constructor
  · apply (le_div_iff₀ hx2).mpr
    rcases le_or_gt x 1 with h|h
    · calc
        _ ≤ share * x^2 * x^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) share_pos.le) hx2.le
        _ = x^4 * packet 1 := by rw [packet_one]; ring
        _ ≤ packet x := packet_lower hx h
    · calc
        _ ≤ share * (1/x^2) * x^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) share_pos.le) hx2.le
        _ = packet 1 := by rw [packet_one]; field_simp
        _ ≤ packet x := (packet_up zero_le_one h).le
  · refine le_min ((div_le_iff₀ hx2).mpr ?_) ((div_le_div_iff_of_pos_right hx2).mpr (packet_large hx))
    exact (packet_small hx).trans_eq (by ring)

theorem touch_law : TouchLaw := by
  refine ⟨share_pos, ?_, ?_⟩
  · norm_num [eqR, thin, lo, sq, one, divR]
  · norm_num [eqR, gain, sq, one, divR, packet_one]

theorem zoom_law : ZoomLaw := by
  intro k r hr v hv
  have hr2 := pow_pos hr 2
  have start : energy (k*r^2) (r^2) = initial k := at_start k hr2
  refine ⟨start, ?_⟩
  have h : passage (k*r^2) (r^2) v r = energy (k*r^2) (r^2) * gain (r^2 / r^2) :=
    ratio_law _ _ _ _ hr2 hv hr
  rw [start, div_self hr2.ne', show gain 1 = share from touch_law.2.2] at h
  exact h

theorem envelope {x : ℝ} (hx : 0 < x) :
    0 ≤ thin x ∧ share * thin x ≤ gain x ∧ gain x ≤ 3 * thin x := by
  have h : share * thin x ≤ gain x ∧ gain x ≤ min (2*x^2) (3/x^2) := scale_law x hx
  change 0 ≤ min (x^2) (1/x^2) ∧ _ ∧ gain x ≤ 3 * min (x^2) (1/x^2)
  refine ⟨le_min (by positivity) (by positivity), h.1, ?_⟩
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 3)]
  apply h.2.trans
  apply min_le_min
  · nlinarith [sq_nonneg x]
  · rw [← mul_div_assoc, mul_one]

theorem escape_law : EscapeLaw := by
  intro s hs
  constructor
  · intro h ε he
    obtain ⟨N,hN⟩ := h (share * ε) (mul_pos share_pos he)
    refine ⟨N, fun n hn => ?_⟩
    have e := envelope (hs n)
    rw [abs_of_nonneg e.1]
    exact (mul_lt_mul_iff_right₀ share_pos).mp
      (e.2.1.trans_lt ((le_abs_self _).trans_lt (hN n hn)))
  · intro h ε he
    obtain ⟨N,hN⟩ := h (ε/3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have e := envelope (hs n)
    rw [abs_of_nonneg ((mul_nonneg share_pos.le e.1).trans e.2.1)]
    have ht := (le_abs_self _).trans_lt (hN n hn)
    exact e.2.2.trans_lt (by dsimp at ht; linarith)

theorem quarter_law : QuarterLaw := by
  intro E a ha r hr
  change E * (3 * (a/2)^2 / (r^2)^2) = E * (3*a^2/(r^2)^2) / 2^2
  field_simp

end TwoScales
