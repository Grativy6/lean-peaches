import Twelfth
import FlipDigits

/- Room A. The exact edge where a slope may still support every
   higher reading. Use the extra forecast digit from #093. -/
namespace EdgeRule
open Window.K Window.Warning Window.Samples Window.Census Finset
set_option maxHeartbeats 2000000

def border (a : ℕ) := 2*a+1
def gap (m a : ℕ) := stride (m+1) a
def level (k m a n v : ℕ) :=
  ∃ s : ℤ, delta (gap m a) total n k = (2*s+1)*2^v
def marked (k m n : ℕ) := FlipDigits.contains (n+2^m-1) (k-2^(m+1))
def preserves (k m a n : ℕ) :=
  ∀ b y : ℕ, border a ≤ b →
    count k (m+1) a n b y = 2^(border a-a)*yes k (border a) y n

theorem level_iff (k m a n v : ℕ) :
    level k m a n v ↔ slope k n (gap m a) ≡ 2^v [MOD 2^(v+1)] := by
  unfold level
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [cast_slope,pow_succ]
  constructor
  · rintro ⟨s,e⟩
    exact ⟨-s,by rw [e];ring⟩
  · rintro ⟨s,e⟩
    refine ⟨-s,?_⟩
    linear_combination -e

theorem double (k m a n : ℕ) (lo : 2^(m+1) ≤ k) (hi : k < 2*2^(m+1))
    (D : level k m a n (border a)) :
    level k m (a+1) n (border a+1) ↔ ¬marked k m n := by
  obtain ⟨s,e⟩ := D
  obtain ⟨u,h⟩ := ShiftError.curve_bit m a n k lo hi
  have eq : delta (gap m (a+1)) total n k =
      2 * delta (gap m a) total n k + curve (m+1) a n k := by
    unfold gap stride curve delta
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_two,←Nat.add_assoc]
    ring
  have exactValue : delta (gap m (a+1)) total n k =
      (2*s+1+ShiftError.marker m k n+2*u)*2^(border a+1) := by
    change curve (m+1) a n k - 2^(border a+1)*ShiftError.marker m k n =
      2^(border a+1+1)*u at h
    rw [eq,e,show (2:ℤ)^(border a+1)=2^(border a)*2 by rw [pow_succ]]
    rw [pow_succ,pow_succ] at h
    linear_combination h
  unfold level marked
  rw [exactValue,← FlipDigits.marker_iff]
  constructor
  · rintro ⟨z,p⟩
    have f := mul_right_cancel₀ (by positivity : (2:ℤ)^(border a+1)≠0) p
    omega
  · intro q
    refine ⟨s+u+(ShiftError.marker m k n:ℤ)/2,?_⟩
    congr 1
    omega

theorem next_ready (k m a n : ℕ) (lo : 2^(m+1) ≤ k) (hi : k < 2*2^(m+1))
    (D : level k m a n (border a)) (M : ¬marked k m n) :
    Stable k (m+1) (a+1) n (border a+1) := by
  exact ⟨by unfold border;omega,(level_iff ..).mp ((double _ _ _ _ lo hi D).mpr M)⟩

theorem follows (k m a n : ℕ) (lo : 2^(m+1) ≤ k) (hi : k < 2*2^(m+1))
    (D : level k m a n (border a)) (M : ¬marked k m n) :
    Stable k (m+1) (a+1) (n+gap m a) (border a+1) := by
  apply next_ready _ _ _ _ lo hi
  · apply (level_iff ..).mpr
    have s := slope_at k (m+1) a n 1 hi
    rw [Nat.mul_one] at s
    exact s.trans ((level_iff ..).mp D)
  · unfold marked at *
    rw [← FlipDigits.marker_iff] at M ⊢
    unfold gap stride
    rw [pow_add,ShiftError.marker_same _ _ _ _ hi]
    exact M

theorem enough (k m a n : ℕ) (lo : 2^(m+1) ≤ k) (hi : k < 2*2^(m+1))
    (D : level k m a n (border a)) (M : ¬marked k m n) :
    preserves k m a n := by
  let v := border a
  have b0 : a≤v := by unfold v border;omega
  have eq := (level_iff ..).mp D
  have slopeEq : ways (n+stride (m+1) a) k = ways n k + slope k n (gap m a) :=
    (Nat.add_sub_of_le (ways_mono_runs k n (n+gap m a) (by omega))).symm
  intro b y B
  change v ≤ b at B
  by_cases e : v=b
  · subst b
    have line (t : ℕ) : ways (n+stride (m+1) a*t) k ≡ ways n k [MOD 2^v] := by
      have x : slope k n (gap m a) ≡ 0 [MOD 2^v] :=
        (eq.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_succ v))).trans
          (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
      have w := (two_readings (m+1) a k n t hi).of_dvd
        (Nat.pow_dvd_pow 2 (show v ≤ 2*a+2 by unfold v border;omega))
      have s := (x.mul_left t).add_left (ways n k)
      rw [Nat.mul_zero,Nat.add_zero] at s
      exact w.symm.trans s
    unfold count yes
    unfold Nat.ModEq at line
    simp_rw [line]
    simp [v]
  have ne := next_ready _ _ _ _ lo hi D M
  have right := follows _ _ _ _ lo hi D M
  unfold gap at right
  rw [divide _ _ _ _ _ _ (show a < b by omega),
      live_count ne hi b y (by omega) (by omega),live_count right hi b y (by omega) (by omega)]
  have shift : ways (n+stride (m+1) a) k % 2^(v+1) =
      (ways n k+2^v) % 2^(v+1) := by
    rw [slopeEq]
    exact eq.add_left _
  unfold yes
  change (if ways n k%2^(v+1)=y%2^(v+1) then 2^(v+1-(a+1)) else 0) +
    (if ways (n+stride (m+1) a) k%2^(v+1)=y%2^(v+1) then 2^(v+1-(a+1)) else 0) =
      2^(v-a)*(if ways n k%2^v=y%2^v then 1 else 0)
  rw [shift,pow_succ 2 v,← opposite_bits _ _ _ (Nat.two_pow_pos v),
    Nat.succ_sub_succ_eq_sub,mul_add]
  simp [mul_ite]

def missing (k a n : ℕ) := ways n k+2^(border a+1)

theorem odd_obstruction (t : ℕ) (s r w : ℤ) :
    (t:ℤ)*(2*s+1)+2*((t:ℤ)/2)*(2*r+1) ≠ 4*w+2 := by
  rcases Int.emod_two_eq_zero_or_one (t:ℤ) with e|e
  · rw [show (t:ℤ)*(2*s+1)+2*((t:ℤ)/2)*(2*r+1) =
        4*((t:ℤ)/2*(s+r+1)) by
          have p : (t:ℤ)=2*((t:ℤ)/2) := by omega
          linear_combination (2*s+1)*p]
    omega
  · rw [show (t:ℤ)*(2*s+1)+2*((t:ℤ)/2)*(2*r+1) =
        4*((t:ℤ)/2*(s+r+1))+2*s+1 by
          have p : (t:ℤ)=2*((t:ℤ)/2)+1 := by omega
          linear_combination (2*s+1)*p]
    omega

theorem absent (k m a n : ℕ) (lo : 2^(m+1) ≤ k) (hi : k < 2*2^(m+1))
    (D : level k m a n (border a)) (M : marked k m n) (t : ℕ) :
    ¬ ways (n+gap m a*t) k ≡ missing k a n [MOD 2^(border a+2)] := by
  intro bad
  have e := (ShiftError.predict m a k n t lo hi).trans bad
  obtain ⟨s,E⟩ := D
  have odd := (FlipDigits.marker_iff m k n).mpr M
  obtain ⟨r,R⟩ : ∃ r : ℤ, (ShiftError.marker m k n:ℤ) = 2*r+1 :=
    ⟨(ShiftError.marker m k n:ℤ)/2,by omega⟩
  change forecast k n (gap m a) t + 2^(border a+1)*(t/2)*ShiftError.marker m k n ≡
    missing k a n [MOD 2^(border a+1+1)] at e
  rw [Nat.modEq_iff_dvd,forecast,missing] at e
  push_cast at e
  rw [cast_slope,E,R,pow_succ (2:ℤ) (border a+1),pow_succ (2:ℤ) (border a)] at e
  obtain ⟨u,h⟩ := e
  apply odd_obstruction t s r (-u)
  apply mul_left_cancel₀ (by positivity : (2:ℤ)^(border a) ≠ 0)
  linear_combination -h

theorem exact_rule (k m a n : ℕ) (lo : 2^(m+1) ≤ k) (hi : k < 2*2^(m+1))
    (D : level k m a n (border a)) :
    preserves k m a n ↔ ¬marked k m n := by
  refine ⟨?_,enough _ _ _ _ lo hi D⟩
  intro h bad
  have e := h (border a+2) (missing k a n) (by omega)
  have no : count k (m+1) a n (border a+2) (missing k a n)=0 := by
    apply sum_eq_zero
    intro t _
    exact ite_eq_right (absent _ _ _ _ lo hi D bad t)
  have y : yes k (border a) (missing k a n) n=1 := by
    unfold yes missing
    rw [pow_succ,Nat.add_mul_mod_self_left,ite_eq_left rfl]
  rw [no,y,mul_one] at e
  exact (Nat.ne_of_gt (Nat.two_pow_pos _)) e.symm

end EdgeRule
