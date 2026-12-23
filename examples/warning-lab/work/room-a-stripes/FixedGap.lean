import FixedPole

namespace Stripes.Fixed

variable {i R σ v j d : ℕ}

def degreeAt (R : ℕ) := 3*2^R
def chosen (i R : ℕ) := i+2^(R+2)
def score (R σ d : ℕ) : ℤ :=
  ↑(2^d:ℕ)-(degreeAt R:ℤ)*((d:ℤ)-σ)
def barrier (i R σ : ℕ) : ℤ := (i:ℤ)+score R σ (R+2)+↑(2^R:ℕ)

structure Room (i σ v R : ℕ) : Prop where
  old : i ≤ σ
  big : σ+v < R
  space : i+2*(R+2)+v < 2^R

theorem has_room (old : i ≤ σ) (v : ℕ) : ∃ R, Room i σ v R := by
  have few (n : ℕ) (above : 4 ≤ n) : 4*n ≤ 2^n := by
    induction n,above using Nat.le_induction with
    | base => decide
    | succ l _ ih => rw [pow_succ];omega
  let R := σ+i+v+5
  have small := few R (by unfold R;omega)
  refine ⟨R,old,?_,?_⟩ <;> unfold R at * <;> omega

theorem score_gap (R σ d : ℕ) :
    score R σ (d+1)-score R σ d=↑(2^d:ℕ)-3*↑(2^R:ℕ) := by
  unfold score degreeAt
  rw [pow_succ]
  push_cast
  ring

theorem lower_score (diff : d ≠ R+2) :
    score R σ (R+2)+↑(2^R:ℕ) ≤ score R σ d := by
  have nonneg : (0:ℤ) ≤ ↑(2^R:ℕ) := by positivity
  rcases lt_or_gt_of_ne diff with lt|gt
  · have down (u : ℕ) (low : d ≤ u) (hi : u ≤ R+1) : score R σ u ≤ score R σ d := by
      induction u,low using Nat.le_induction with
      | base => omega
      | succ x _ ih =>
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : x ≤ R)
        have := score_gap R σ x
        have := ih (by omega)
        omega
    have last := down (R+1) (by omega) le_rfl
    have diff := score_gap R σ (R+1)
    rw [show R+1+1=R+2 from rfl,pow_succ] at diff
    push_cast at diff nonneg ⊢
    omega
  induction d,gt using Nat.le_induction with
  | base =>
    have diff := score_gap R σ (R+2)
    rw [pow_succ,pow_succ] at diff
    change _ ≤ score R σ (R+2+1)
    push_cast at diff nonneg ⊢
    omega
  | succ x ge ih =>
    have price := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : R+2 ≤ x)
    rw [pow_succ,pow_succ] at price
    have := score_gap R σ x
    have := ih (by omega)
    change _ ≤ score R σ (x+1)
    omega

theorem barrier_negative (ok : Room i σ v R) : barrier i R σ < 0 := by
  have large := ok.big
  have room := ok.space
  have cost := mul_le_mul_of_nonneg_left (by omega : (3:ℤ) ≤ (↑(R+2:ℕ):ℤ)-σ)
    (by unfold degreeAt;positivity : 0 ≤ (degreeAt R:ℤ))
  unfold barrier score
  unfold degreeAt at cost ⊢
  rw [pow_succ,pow_succ]
  omega

theorem order_gap (ok : Room i σ v R) (far : σ < d)
    (paid : (2:ℤ)^d ∣ (j:ℤ)-i) (apart : j≠i) (other : j≠chosen i R) :
    barrier i R σ ≤ (j:ℤ)-(degreeAt R:ℤ)*((d:ℤ)-σ) := by
  have high : i < 2^d :=
    (Nat.lt_two_pow_self (n:=i)).trans_le (Nat.pow_le_pow_right (by decide) (ok.old.trans far.le))
  have bound := Nat.le_of_dvd (show 0 < ((j:ℤ)-i).natAbs from Int.natAbs_pos.mpr (by omega))
    (Int.natAbs_dvd_natAbs.mpr paid)
  rw [Int.natAbs_pow,show (Int.natAbs 2)=2 from rfl] at bound
  have le : i+2^d ≤ j := by omega
  by_cases eq : d=R+2
  · subst d
    have div : 2^(R+2) ∣ j-i := by
      rw [← Nat.cast_sub (by omega : i ≤ j)] at paid
      exact_mod_cast paid
    obtain ⟨k,h⟩ := div
    unfold chosen at other
    have two : 2 ≤ k := by
      have := Nat.two_pow_pos (R+2)
      by_contra! bad
      rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> simp at h <;> omega
    have := Nat.mul_le_mul_left (2^(R+2)) two
    unfold barrier score
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : R ≤ R+2)
    omega
  have gap := lower_score (σ:=σ) eq
  unfold barrier
  unfold score at gap ⊢
  omega

end Stripes.Fixed
