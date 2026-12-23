import FarGrowth

namespace Stripes.Lift
open Window.K

/-- A bound for every proper partial sum in an even row.
    The gap s between complementary cutoffs is positive. Small s uses
    a cleared product. Large s uses M blocks of P consecutive ratios. -/
theorem row_bound {a P M p g : ℕ} (even : 2 ∣ a) (pos : 0 < P)
    (bits : a < 2^p) (size : a ≤ 2*P^2*M)
    (near : p*(4*P*M+1) ≤ g) (far : p+a ≤ M+g) (low : g ≤ a)
    (B : ℕ) (prop : B < a) : ¬ 2^g ∣ ways a B := by
  intro dv
  let c := a-1-B
  have total : B+c+1=a := by unfold c;omega
  have vals := complementary B c
  rw [total] at vals
  have other : 2^g ∣ ways a c := by
    rw [Nat.dvd_add_iff_right dv,vals]
    exact pow_dvd_pow _ low
  have go (b s : ℕ) (gap : 0 < s) (row : a=b+(b+s)+1)
      (left : 2^g ∣ ways a b) (right : 2^g ∣ ways a (b+s)) : False := by
    rcases lt_or_ge s (4*P*M) with small|space
    · exact near_contradiction (by omega) gap bits
        ((Nat.mul_le_mul_left _ (by omega : s+2 ≤ 4*P*M+1)).trans near) left right
    · exact far_contradiction row space size pos bits far left
  rcases lt_or_ge B c with lt|ge
  · exact go B (c-B) (by omega) (by omega) dv (by rwa [Nat.add_sub_of_le lt.le])
  · exact go c (B-c) (by omega) (by omega) other (by rwa [Nat.add_sub_of_le ge])

/-- P = 2^(J/2), so P² times J is precisely the required exponent. -/
def block (r : ℕ) := 2^(J r/2)

theorem block_square {r : ℕ} (start : 5 ≤ r) : 2^L r = block r ^ 2 * J r := by
  have even : 2 ∣ J r := dvd_pow_self _ (by omega : r ≠ 0)
  have eq : J r / 2 * 2 = J r := Nat.div_mul_cancel even
  rw [L,pow_add,block,← pow_mul,eq]
  rfl

theorem block_wide {r : ℕ} (start : 5 ≤ r) : 32*J r ≤ block r := by
  have h : 2*(r+5) ≤ J r := by
    induction r,start using Nat.le_induction with
    | base => decide
    | succ i _ ih =>
      unfold J at *
      rw [pow_succ]
      omega
  change 2^5*2^r ≤ 2^(J r/2)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem room_near {r : ℕ} (start : 5 ≤ r) :
    (L r+1)*(4*block r*(3*J r)+1) ≤ 2^L r := by
  have small : L r+1 ≤ 2*J r := by
    have lt : r < J r := Nat.lt_two_pow_self
    unfold L
    omega
  have pos : 0 < block r * J r := Nat.mul_pos (Nat.two_pow_pos _) (J_pos r)
  have wide := block_wide start
  rw [block_square start]
  calc
    _ ≤ 2*J r * (16*(block r*J r)) := by
      apply Nat.mul_le_mul small
      rw [show 4*block r*(3*J r) = 12*(block r*J r) by ring]
      omega
    _ = (32*J r)*block r*J r := by ring
    _ ≤ _ := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ wide)

theorem room_far (r : ℕ) : L r+1+A r ≤ 3*J r+2^L r := by
  have lt : r < J r := Nat.lt_two_pow_self
  rw [A]
  unfold L
  omega

/-- The two estimates overlap for every r≥5. -/
theorem room_all {r : ℕ} (start : 5 ≤ r) : Room r := by
  have lt := r_lt_L r
  have even : 2 ∣ A r := dvd_add (dvd_pow_self _ (by omega : L r ≠ 0))
    (dvd_pow_self _ (by omega : r ≠ 0))
  have size : A r ≤ 2*block r^2*(3*J r) := by
    have b := J_lt_high r
    rw [A,block_square start,show 2*block r^2*(3*J r)=6*(block r^2*J r) by ring]
    rw [block_square start] at b
    omega
  have bits : A r < 2^(L r+1) := by
    rw [A,pow_succ]
    have := J_lt_high r
    omega
  intro B lim bad
  have dv : 2^(2^L r) ∣ ways (A r) B := by exact_mod_cast bad
  have le : 2^L r ≤ A r := Nat.le_add_right _ _
  exact row_bound even (Nat.two_pow_pos _) bits size (room_near start)
    (room_far r) le B (lim.trans_le le) dv

theorem available {r t b : ℕ} {s : Finset ℕ} (start : 5 ≤ r)
    (C : Setting r t s) (full : Finset.range (2^L r) ⊆ s) (small : b < J r) :
    ∃ u : ℕ, L r ≤ u ∧ u+2*J r < A r+r ∧
      ∀ N : ℕ, u < N → ∃ K < 2^(N+1),
        ∀ k : ℕ, k % 2^(N+1) = K → Chosen r t b u N k s :=
  C.with_room full small (room_all start)

end Stripes.Lift
