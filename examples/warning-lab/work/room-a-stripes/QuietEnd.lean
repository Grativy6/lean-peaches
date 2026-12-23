import CylinderFlow

noncomputable section
namespace Stripes.Frequency
open Density Window.Settling Phase Parity

variable {b k e a d s c D N : ℕ}

theorem ways_bound (b : ℕ) (small : a < 2^s) :
    Window.K.ways a b ≤ (b+1)*2^(s*b) := by
  induction b with
  | zero =>
    have base : Window.K.ways a 0=1 := by cases a <;> rfl
    simp [base]
  | succ b ih =>
    rw [Lift.extra,Nat.succ_mul (b+1)]
    apply Nat.add_le_add
    · exact ih.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left s (Nat.le_succ _))))
    · rw [pow_mul]
      exact (Nat.choose_le_pow a (b+1)).trans (Nat.pow_le_pow_left small.le _)

/-- A natural representative under the cutoff has a nonzero value
    too small to hide the constant at precision d. -/
theorem low_constant (tiny : a < 2^s) (price : (b+1).factorial < 2^c)
    (deep : c+s*b ≤ d) : size b a d = 0 := by
  have bound : b.factorial * Window.K.ways a b < 2^d := by
    calc
      _ ≤ b.factorial*((b+1)*2^(s*b)) := Nat.mul_le_mul_left _ (ways_bound b tiny)
      _ = (b+1).factorial*2^(s*b) := by rw [Nat.factorial_succ];ring
      _ < 2^c * 2^(s*b) := Nat.mul_lt_mul_of_pos_right price (Nat.two_pow_pos _)
      _ ≤ 2^d := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) deep
  have bad : ¬ (2:ℤ)^d ∣ (cleared b).eval (a:ℤ) := by
    rw [cleared_at]
    intro dv
    have num : 2^d ∣ b.factorial * Window.K.ways a b := by exact_mod_cast dv
    exact (Nat.not_le_of_lt bound) (Nat.le_of_dvd
      (Nat.mul_pos (Nat.factorial_pos _) (Window.K.positive _ _)) num)
  obtain ⟨_,_,layer⟩ := Stripes.Tree.off_path bad
  exact layer.degree

theorem thin_later (b : ℕ) (late : horizon b ≤ d) :
    Thin (cleared b) d := by
  induction d,late using Nat.le_induction with
  | base => exact thin_by_horizon _
  | succ i _ ih =>
    intro a lo
    rw [pow_succ] at lo
    by_cases left : a < 2^i
    · have := Stripes.split (cleared b) a i
      have := ih a left
      omega
    · have high : a-2^i < 2^i := by omega
      have split := Stripes.split (cleared b) (a-2^i) i
      rw [Nat.sub_add_cancel (by omega : 2^i ≤ a)] at split
      have := ih _ high
      omega

def Calm (k s a d : ℕ) : Prop :=
  symbol k a d ≤ 2 ∧ (a < 2^s → symbol k a d ≤ 1)

theorem initial_calm (rem : k%2^e=b) (enough : vf b+tri D+D < e)
    (late : horizon b ≤ D) (price : (b+1).factorial < 2^c)
    (deep : c+s*b ≤ D) (lo : a < 2^D) : Calm k s a D := by
  have thin : size b a D ≤ 1 := thin_later b late a lo
  have eq := same_index rem lo enough
  have flow := symbol_eq (k:=b) lo
  refine ⟨by omega,fun tiny => ?_⟩
  have := low_constant tiny price deep
  omega

theorem calm_step (lo : a < 2^d) (past : 4 ≤ d) (wide : s ≤ d)
    (quiet : Calm k s a d) (no : 2^s ≤ a → ¬ Seed k a d) :
    loss (cleared k) a d=0 ∧ Calm k s a (d+1) ∧ Calm k s (a+2^d) (d+1) := by
  have absent : ¬ Seed k a d := by
    by_cases big : 2^s ≤ a
    · exact no big
    · intro seed
      have := quiet.2 (by omega)
      rw [seed.2.1] at this
      omega
  obtain ⟨l,r,z⟩ := last_two le_rfl lo past quiet.1 absent
  have flow := symbol_balance k lo
  have right := positive_right lo past k
  have le : size k a (d+1)+size k (a+2^d) (d+1) ≤ size k a d := Stripes.split _ _ _
  have big := Nat.pow_le_pow_right (by decide : 0 < 2) wide
  exact ⟨z,⟨l,fun low => by have := quiet.2 low;omega⟩,r,fun low => by omega⟩

def NoSeed (k s D N : ℕ) : Prop :=
  ∀ i a, D ≤ i → i < N → 2^s ≤ a → ¬ Seed k a i

theorem calm_levels (init : ∀ a < 2^D, Calm k s a D) (large : 4 ≤ D)
    (wide : s ≤ D) (guard : NoSeed k s D N) (hd : D ≤ d) (dn : d ≤ N) :
    ∀ a < 2^d, Calm k s a d := by
  induction d,hd using Nat.le_induction with
  | base => exact init
  | succ i hi ih =>
    intro a low
    rw [pow_succ] at low
    have step (x : ℕ) (lo : x < 2^i) := calm_step lo (large.trans hi) (wide.trans hi)
      (ih (by omega) x lo) (guard _ _ hi dn)
    by_cases left : a < 2^i
    · exact (step _ left).2.1
    · have g := (step (a-2^i) (by omega)).2.2
      rwa [Nat.sub_add_cancel (by omega : 2^i ≤ a)] at g

end Stripes.Frequency
