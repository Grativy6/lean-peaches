import clients.SignMoments

/-! Even moments of a sum of signs. Pair each assignment with its
one-label flip and factor the difference of two odd powers. -/
namespace CleanPeaches.SignMoments
open Finset ParityGraph

theorem total_flip {H d : ℕ} (mem : d ∈ labels H) (S : Finset ℕ) :
    total H (ParityGraph.flip d S) = total H S - 2*sign S d := by
  have eq (i : ℕ) (_ : i ∈ labels H) :
      sign (ParityGraph.flip d S) i = sign S i - (if i=d then 2*sign S d else 0) := by
    rw [flipped]
    by_cases p : i=d
    · subst i;simp;ring
    · simp [p]
  rw [total,total,sum_congr rfl eq,sum_sub_distrib,sum_ite_eq',ite_eq_left mem]

theorem even_abs (x : ℤ) (k : ℕ) : |x|^(2*k) = x^(2*k) := by
  rw [pow_mul,sq_abs,pow_mul]

theorem terms (x y : ℤ) (k i : ℕ) (h : i ∈ range (2*k+1)) :
    x^i*y^(2*k+1-1-i) ≤ x^(2*k)+y^(2*k) := by
  let M := max |x| |y|
  have xp : |x| ≤ M := le_max_left ..
  have yp : |y| ≤ M := le_max_right ..
  have mp := (abs_nonneg x).trans xp
  have le : i ≤ 2*k := Nat.le_of_lt_succ (mem_range.mp h)
  apply (le_abs_self _).trans
  rw [abs_mul,abs_pow,abs_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) xp _)
    (pow_le_pow_left₀ (abs_nonneg _) yp _) (by positivity) (by positivity)).trans
  rw [←pow_add,Nat.add_sub_cancel,Nat.add_sub_of_le le,←even_abs x,←even_abs y]
  unfold M
  rcases le_total |x| |y| with e|e
  · rw [max_eq_right e];exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left e];exact le_add_of_nonneg_right (by positivity)

theorem paired (x y v : ℤ) (diff : x-y=2*v) (unit : v^2=1) (k : ℕ) :
    v*(x^(2*k+1)-y^(2*k+1)) ≤ 2*(2*(k:ℤ)+1)*(x^(2*k)+y^(2*k)) := by
  have h := sum_le_card_nsmul _ _ _ (terms x y k)
  rw [card_range,nsmul_eq_mul] at h
  push_cast at h
  rw [← geom_sum₂_mul,diff]
  simp only [Nat.add_sub_cancel]
  linear_combination 2*h + 2*(∑ i ∈ range (2*k+1), x^i*y^(2*k-i))*unit

def gross (H k : ℕ) := ∑ S ∈ colors H, total H S ^ (2*k)

theorem single_bound {H d : ℕ} (mem : d ∈ labels H) (k : ℕ) :
    (∑ S ∈ colors H, sign S d * total H S ^ (2*k+1)) ≤
      2*(2*(k:ℤ)+1)*gross H k := by
  have point (S : Finset ℕ) (_ : S ∈ colors H) :=
    paired (total H S) (total H (ParityGraph.flip d S)) (sign S d)
      (by rw [total_flip mem];ring) (by unfold sign;split <;> norm_num) k
  have t := sum_le_sum point
  have q := permute mem (fun S ↦ sign S d * total H S ^ (2*k+1))
  simp only [flipped,ite_true,neg_mul,sum_neg_distrib] at q
  simp only [mul_sub,sum_sub_distrib,← mul_sum,sum_add_distrib] at t
  rw [permute mem (fun S ↦ total H S ^ (2*k))] at t
  unfold gross
  linarith only [t,q]

theorem rising (H k : ℕ) :
    gross H (k+1) ≤ (H:ℤ)*(2*(2*(k:ℤ)+1)*gross H k) := by
  have h := sum_le_card_nsmul (labels H)
    (fun d ↦ ∑ S ∈ colors H, sign S d * total H S ^ (2*k+1))
    (2*(2*(k:ℤ)+1)*gross H k) (fun _ hd ↦ single_bound hd k)
  rw [sum_comm,nsmul_eq_mul,show (labels H).card = H by simp [labels]] at h
  apply le_trans _ h
  refine sum_le_sum fun S _ ↦ ?_
  rw [←sum_mul,←total,show 2*(k+1)=2*k+1+1 by omega,pow_succ,mul_comm]
theorem ceiling (H k : ℕ) :
    gross H k ≤ 2^H * (4*(k:ℤ)*H)^k := by
  induction k with
  | zero =>
    simp [gross,colors_card]
  | succ k ih =>
    apply (rising H k).trans
    rw [← mul_assoc]
    apply (mul_le_mul_of_nonneg_left ih (by positivity :
      0 ≤ (H:ℤ)*(2*(2*(k:ℤ)+1)))).trans
    rw [Nat.cast_add_one]
    have a : (H:ℤ)*(2*(2*(k:ℤ)+1)) ≤ 4*((k:ℤ)+1)*H := by nlinarith
    have b : 4*(k:ℤ)*H ≤ 4*((k:ℤ)+1)*H := by nlinarith
    apply (mul_le_mul a (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) b k) (by positivity : (0:ℤ) ≤ 2^H)) (by positivity)
      (by positivity)).trans_eq
    rw [pow_succ]
    ring

theorem graph (H n k : ℕ) :
    (∑ S ∈ colors H, (imbalance (edges H n) S).natAbs ^ (2*k)) ≤
      2^H*(8*k*H)^(2*k) := by
  have h := (dominate H n (2*k)).trans (ceiling H (2*k))
  rw [Nat.cast_mul,Nat.cast_ofNat,show 4*(2*(k:ℤ))*H = 8*(k:ℤ)*H by ring] at h
  apply (Nat.cast_le (α:=ℤ)).mp
  simp only [Nat.cast_sum,Nat.cast_pow,Int.natCast_natAbs,even_abs,Nat.cast_ofNat,Nat.cast_mul]
  exact h

end CleanPeaches.SignMoments
