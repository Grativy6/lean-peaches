import Gate249

/- A scalar passive device. Charges and release are paid in ledger units.
   Dissipate the entire variable release. Bank only a fixed part of the
   guaranteed 68. A read uses only the preceding pulses. -/
noncomputable section
namespace Bucket
open Leaky Power ExamplePrice

def trace (r f : ℝ) (F : ℕ → ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => F n (r * trace r f F n + f)

def bank (s m : ℝ) (n : ℕ) := s * (m * unitPrice) * series s n

theorem bank_step (s m : ℝ) (n : ℕ) :
    bank s m (n+1) = s * (bank s m n + m * unitPrice) := by
  rw [bank, bank, series]
  ring

theorem bank_bounds {s m : ℝ} (hs : valid s) (hm : 0 ≤ m ∧ m ≤ 68)
    (v : s ≤ 0.99941) (n : ℕ) : 0 ≤ bank s m n ∧ bank s m n ≤ 70 := by
  induction n with
  | zero => norm_num [bank,series]
  | succ n ih =>
    rw [bank_step]
    have p := mul_nonneg hm.1 (by linarith [currency.1] : 0 ≤ unitPrice)
    have c := mul_le_mul hm.2 currency.2.1.le
      (show 0 ≤ unitPrice by linarith [currency.1]) (by norm_num)
    have l := add_nonneg ih.1 p
    exact ⟨mul_nonneg hs.1 l, by linarith [mul_le_mul v (add_le_add ih.2 c) l (by norm_num)]⟩

/-- With m units banked on each pulse, at least this much survives. -/
theorem bank_lower {s m : ℝ} (hs : valid s) (hm : 0 ≤ m) (n : ℕ) :
    (n:ℝ) * (1 - n * (1-s)) * (m * unitPrice) ≤ bank s m n := by
  have hu : 0 ≤ m * unitPrice := mul_nonneg hm (by linarith [currency.1])
  induction n with
  | zero => simp [bank,series]
  | succ n ih =>
    rw [bank_step]
    push_cast
    have low := mul_le_mul_of_nonneg_left (add_le_add_left ih (m * unitPrice)) hs.1
    have e : 0 ≤ ((n:ℝ) * (1-s))^2 + (n:ℝ) * (1-s) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hs.2))
    linarith only [low,mul_nonneg e hu]

theorem conservative (u d m : ℝ) :
    (u-d) + d + (68-m) + m = u+68 := by ring

/-- Nothing that contracts distances between the two balances can
    produce a funded single read, at these losses. -/
def Gentle (F : ℝ → ℝ) := ∀ x y, |F y-F x| ≤ |y-x|

theorem quiet_gap {r : ℝ} (hr : valid r) (u : r ≤ 0.99941)
    {F : ℕ → ℝ → ℝ} (hg : ∀ i, Gentle (F i)) (n : ℕ) :
    |trace r b F n - trace r a F n| ≤ 0.0000351 := by
  induction n with
  | zero => norm_num [trace]
  | succ n ih =>
    rw [trace,trace]
    refine (hg n _ _).trans ?_
    rw [show r * trace r b F n + b - (r * trace r a F n + a) =
        r * (trace r b F n - trace r a F n) + delta by unfold delta; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hr.1,abs_of_pos (show 0 < delta by linarith [delta_bounds.1])]
    linarith [mul_le_mul u ih (abs_nonneg _) (by norm_num),delta_bounds.2]

theorem too_close {E x y : ℝ} (_ep : 0 ≤ E) (ec : E ≤ 70)
    (h : |y-x| ≤ 0.0000351) : E * (y-x)^2 < 4*noise := by
  have q := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at q
  linarith [mul_le_mul ec q (sq_nonneg _) (by norm_num),currency.2.2.1]

theorem quiet_forever {r : ℝ} (hr : valid r) (u : r ≤ 0.99941)
    {F : ℕ → ℝ → ℝ} (hg : ∀ i, Gentle (F i)) (n : ℕ)
    {E : ℝ} (ep : 0 ≤ E) (ec : E ≤ 70) :
    E * (trace r b F n - trace r a F n)^2 < 4*noise :=
  too_close ep ec (quiet_gap hr u hg n)

/-- A fixed rim spills only the excess. -/
def rim (x : ℝ) := min 1 x

theorem rim_quiet : Gentle rim := by
  intro x y
  unfold rim
  apply abs_le.mpr
  have p := le_abs_self (y-x)
  have q := neg_le_abs (y-x)
  rcases le_total 1 y with h|h <;> rcases le_total 1 x with g|g <;>
    simp only [min_eq_left, min_eq_right, h, g] <;> constructor <;> linarith

theorem rim_full {r f : ℝ} (hr : 0.99 ≤ r) (hf : 0.51 ≤ f ∧ f < 1) (n : ℕ) :
    trace r f (fun _ => rim) (n+2) = 1 := by
  induction n with
  | zero =>
    simp only [trace,mul_zero,zero_add,rim,min_eq_right hf.2.le]
    exact min_eq_left (by linarith [mul_le_mul hr hf.1 (by norm_num) (by linarith)])
  | succ n ih =>
    rw [trace,ih,mul_one]
    exact min_eq_left (by linarith [hf.1])

/-- Continuous draining law. The contact height t can move. No digital
    output tells the reader which part of the ramp was visited. -/
def release (g t u : ℝ) := min 1 (g * max 0 (u-t))
def keep (g t u : ℝ) := u - release g t u

theorem continuous_keep (g t : ℝ) : Continuous (keep g t) := by
  unfold keep release
  fun_prop

theorem release_bound {g t u : ℝ} (hg : 0 ≤ g) (ht : g * (1-t) ≤ 1) (hu : 0 ≤ u)
    (ht' : 0 ≤ t) : 0 ≤ release g t u ∧ release g t u ≤ u := by
  unfold release
  refine ⟨le_min (by norm_num) (mul_nonneg hg (le_max_left _ _)), ?_⟩
  by_cases big : 1 ≤ u
  · exact (min_le_left _ _).trans big
  refine (min_le_right _ _).trans ?_
  rw [mul_max_of_nonneg _ _ hg,mul_zero]
  refine max_le hu ?_
  by_cases gain : g ≤ 1
  · nlinarith
  · nlinarith

theorem budget {g t u m : ℝ} (hg : 0 ≤ g) (ht : g * (1-t) ≤ 1)
    (hu : 0 ≤ u) (ht' : 0 ≤ t) (hm : 0 ≤ m ∧ m ≤ 68) :
    0 ≤ keep g t u ∧ 0 ≤ release g t u ∧ 0 ≤ 68-m ∧ 0 ≤ m ∧
    keep g t u + release g t u + (68-m) + m = u+68 := by
  have h := release_bound hg ht hu ht'
  exact ⟨sub_nonneg.mpr h.2,h.1,sub_nonneg.mpr hm.2,hm.1,conservative _ _ _⟩

theorem ordered {g : ℝ} (hg : 0 ≤ g) {x y t : ℝ} (xy : x ≤ y) :
    0 ≤ release g t y - release g t x ∧ release g t y - release g t x ≤ g*(y-x) := by
  have p : max 0 (x-t) ≤ max 0 (y-t) := max_le_max le_rfl (by linarith)
  have q : max 0 (y-t) ≤ max 0 (x-t) + (y-x) := by
    apply max_le <;> linarith [le_max_left (0:ℝ) (x-t),le_max_right (0:ℝ) (x-t)]
  have w := mul_le_mul_of_nonneg_left q hg
  rw [mul_add] at w
  have n := mul_nonneg hg (sub_nonneg.mpr xy)
  unfold release
  refine ⟨sub_nonneg.mpr (min_le_min le_rfl (mul_le_mul_of_nonneg_left p hg)),?_⟩
  rw [sub_le_iff_le_add',← min_add_add_right]
  exact min_le_min (by linarith) w

theorem gentle_iff {g : ℝ} (hg : 0 ≤ g) (t : ℝ) : Gentle (keep g t) ↔ g ≤ 2 := by
  constructor
  · intro h
    by_contra! high
    have pos : 0 < g := by linarith
    have inv : 0 < 1/g := by positivity
    have m := h t (t+1/g)
    have r : release g t (t+1/g) = 1 := by
      rw [release,add_sub_cancel_left,max_eq_right inv.le,mul_one_div,div_self pos.ne',min_self]
    have l : release g t t = 0 := by norm_num [release]
    rw [keep,keep,r,l,add_sub_cancel_left,abs_of_pos inv] at m
    have v : 1/g < 1/2 := by rw [div_lt_iff₀ pos];linarith
    linarith [(abs_le.mp m).1]
  · intro upper
    have forward (x y : ℝ) (h : x ≤ y) : |keep g t y-keep g t x| ≤ |y-x| := by
      have w := ordered hg (t:=t) h
      rw [abs_of_nonneg (sub_nonneg.mpr h),abs_le]
      unfold keep
      constructor <;> nlinarith [w.1,w.2]
    intro x y
    rcases le_total x y with h|h
    · exact forward x y h
    · rw [abs_sub_comm,abs_sub_comm y]
      exact forward y x h

end Bucket
