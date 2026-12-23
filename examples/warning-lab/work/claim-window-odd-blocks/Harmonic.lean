import HarmonicPair

noncomputable section
namespace Window.Block
open Finset

-- Half-period pairing adds a factor 2 to the sum, keeping the quotient odd.
theorem block_sum (t : ℕ) (f : ℕ → R) (odd : One (f 0))
    (delta : ∀ i j : ℕ, i < 2^t → j < 2^t → 4*((i:R)-j) ∣ f i-f j) :
    ∃ z : R, One z ∧ (∑ i ∈ range (2^t), f i) = 2^t * z := by
  induction t with
  | zero => exact ⟨f 0,odd,by simp⟩
  | succ t ih =>
    have up := Nat.pow_le_pow_right (by decide : 0<2) (show t≤t+1 by omega)
    obtain ⟨z,one,e⟩ := ih (fun i j hi hj => delta i j (hi.trans_le up) (hj.trans_le up))
    have d : (2:R)^(t+2) ∣ ∑ i ∈ range (2^t), (f (2^t+i)-f i) := by
      apply Finset.dvd_sum
      intro i hi
      have lt := mem_range.mp hi
      have u := delta (2^t+i) i (by rw [Nat.pow_succ];omega) (lt.trans_le up)
      push_cast at u
      rwa [add_sub_cancel_right,mul_comm,show (4:R) = 2^2 by norm_num,←pow_add] at u
    obtain ⟨c,hc⟩ := d
    rw [sum_sub_distrib,e] at hc
    refine ⟨z+2*c,one.add (dvd_mul_right _ _),?_⟩
    rw [Nat.pow_succ,Nat.mul_two,sum_range_add,e]
    rw [pow_succ (2:R) (t+1),pow_succ] at hc
    rw [pow_succ]
    linear_combination hc

def harmonic (t a : ℕ) := ∑ j ∈ range (2^t), reciprocal (2^t*a+j)

theorem harmonic_pairs (t a : ℕ) :
    harmonic (t+1) a = (2:R)^(t+2)*O a * ∑ j ∈ range (2^t), pair t a j := by
  unfold harmonic
  have e : (∑ j ∈ range (2^t), reciprocal (2^(t+1)*a+(2^t+j))) =
      ∑ j ∈ range (2^t), reciprocal (right t a j) := by
    rw [←sum_range_reflect (fun j => reciprocal (2^(t+1)*a+(2^t+j)))]
    apply sum_congr rfl
    intro j hj
    have lt := mem_range.mp hj
    unfold right
    congr 2
    rw [Nat.pow_succ]
    omega
  have u : 2^(t+1) = (2:ℕ)^t+2^t := by rw [Nat.pow_succ,Nat.mul_two]
  conv => lhs; arg 1; arg 1; rw [u]
  rw [sum_range_add,e,←sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [←pair_sum t a j (mem_range.mp hj),pair]
  change reciprocal (left t a j)+reciprocal (right t a j) = _
  linear_combination -reciprocal (right t a j)*odd_inv (left t a j)
    -reciprocal (left t a j)*odd_inv (right t a j)

theorem paired_normal (t : ℕ) :
    ∃ g, Smooth g ∧ (∀ a, One (g a)) ∧ ∀ a,
      (∑ j ∈ range (2^t), pair t a j) = (2:R)^t*g a := by
  choose g odd sum using fun a => block_sum t (pair t a) (pair_one t a 0) (within t a)
  refine ⟨g,?_,odd,sum⟩
  intro a b
  apply (mul_dvd_mul_iff_left (pow_ne_zero t two_ne)).mp
  rw [mul_sub _ (g a),←sum,←sum,←sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  apply dvd_trans _ (across t a b i)
  rw [←mul_assoc,←pow_succ]
  exact mul_dvd_mul_right (pow_dvd_pow _ (by omega : t+1≤t+2)) _

theorem harmonic_normal (t : ℕ) :
    ∃ g, Smooth g ∧ (∀ a, One (g a)) ∧ ∀ a, harmonic t a = (2:R)^(2*t)*g a := by
  cases t with
  | zero =>
    refine ⟨reciprocal,reciprocal_diff,reciprocal_one,?_⟩
    intro a
    simp [harmonic]
  | succ t =>
    obtain ⟨g,smooth,odd,e⟩ := paired_normal t
    have slope : Smooth O := fun a b => by unfold O; rw [add_sub_add_right_eq_sub,←mul_sub]
    refine ⟨fun a => O a*g a,slope.mul smooth,fun a => (O_one _).mul (odd _),?_⟩
    intro a
    rw [harmonic_pairs,e,show 2*(t+1)=t+2+t by omega,pow_add (2:R) (t+2)]
    ring

end Window.Block
