import FixedCases

namespace Window.Rivals
open Window.Amp

def permitted (x : ℕ) := 888030 < x ∧ x ≤ 1332044
def truth : ℕ := 1285624
def effective (m : ℕ) := m / Nat.gcd m 420
def stride : List ℕ → ℕ
  | [] => 1
  | m::tail => Nat.lcm (effective m) (stride tail)
def same (p : List ℕ) (x y : ℕ) := ∀ m∈p,(420*x)%m=(420*y)%m
def valid (p : List ℕ) := ∀ m∈p,0<m
def only (p : List ℕ) := ∀ x, permitted x → same p x truth → x=truth
def all_counts (p : List ℕ) := ∀ x y, permitted x → permitted y → same p x y → x=y

theorem stride_pos {p : List ℕ} (h : valid p) : 0<stride p := by
  induction p with
  | nil => exact Nat.zero_lt_one
  | cons m p ih =>
    have hm := h m List.mem_cons_self
    exact Nat.lcm_pos (Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hm)) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem one (m x y : ℕ) :
    420*x ≡ 420*y [MOD m] ↔ effective m ∣ ((y:ℤ)-x).natAbs := by
  rw [Nat.modEq_iff_dvd,Nat.cast_mul,Nat.cast_mul,←mul_sub,
    ←Int.natAbs_dvd_natAbs,Int.natAbs_mul,effective,spacing_spec (by decide : 0<420)]
  rfl

theorem spaced (p : List ℕ) (x y : ℕ) : same p x y ↔ x ≡ y [MOD stride p] := by
  rw [Nat.modEq_iff_dvd,←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  induction p with
  | nil => exact iff_of_true (by simp [same]) (one_dvd _)
  | cons m p ih =>
    rw [stride,Nat.lcm_dvd_iff,←ih,←one]
    simp only [same,List.forall_mem_cons,Nat.ModEq]

theorem actual_price {p : List ℕ} (h : valid p) : only p ↔ 397594≤stride p := by
  have hp := stride_pos h
  constructor
  · intro u
    by_contra! small
    have a : same p (truth-stride p) truth :=
      (spaced _ _ _).mpr ((Nat.modEq_iff_dvd' (Nat.sub_le _ _)).mpr
        (by rw [Nat.sub_sub_self (by unfold truth;omega)]))
    have e := u _ (by unfold permitted truth;omega) a
    unfold truth at e
    omega
  · intro big x a b
    apply ((spaced _ _ _).mp b).eq_of_abs_lt
    unfold permitted at a
    unfold truth
    rw [abs_lt]
    omega

theorem uniform_price {p : List ℕ} (h : valid p) : all_counts p ↔ 444014≤stride p := by
  have hp := stride_pos h
  constructor
  · intro u
    by_contra! small
    have a : same p (888031+stride p) 888031 :=
      (spaced _ _ _).mpr (Nat.add_mod_right _ _)
    have := u _ _ (by unfold permitted; omega) (by decide : 888030<888031 ∧ 888031≤1332044) a
    omega
  · intro big x y a b c
    apply ((spaced _ _ _).mp c).eq_of_abs_lt
    unfold permitted at a b
    rw [abs_lt]
    omega

end Window.Rivals
