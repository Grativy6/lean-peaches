import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/- A common multiple for the whole d-th row, kept small enough
   to control a block of consecutive binomial coefficients. -/
namespace Window.Center
open Finset

private theorem next_half (d h : ℕ) (e : h < d) : (d+1).choose (h+1) ≤ 2^d := by
  have member : ({h,h+1} : Finset ℕ) ⊆ range (d+1) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_range]
    omega
  have le := sum_le_sum_of_subset_of_nonneg (f:=fun i => d.choose i) member
    (fun i _ _ => Nat.zero_le _)
  rw [sum_insert (by simp),sum_singleton,Nat.sum_range_choose] at le
  rw [Nat.choose_succ_succ']
  exact le

theorem common_row (d : ℕ) : ∃ B : ℕ, 0 < B ∧
    (∀ i, i ≤ d → d.choose i ∣ B) ∧ (d+1)*B ≤ 4^d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases z : d = 0
    · subst d
      refine ⟨1,by decide,?_,by decide⟩
      intro i hi
      have : i=0 := by omega
      subst i; decide
    let h := d/2
    have hd : h < d := by unfold h;omega
    obtain ⟨b,hb,db,ub⟩ := ih h hd
    have small (i : ℕ) (lo : i ≤ h) : d.choose i ∣ d.choose h*b := by
      obtain ⟨t,et⟩ := db i lo
      rw [et,←Nat.mul_assoc,Nat.choose_mul lo]
      exact dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
    refine ⟨d.choose h*b,Nat.mul_pos (Nat.choose_pos hd.le) hb,?_,?_⟩
    · intro j hj
      by_cases l : j ≤ h
      · exact small _ l
      · rw [←Nat.choose_symm hj]
        exact small _ (by unfold h at l ⊢;omega)
    · calc
        (d+1)*(d.choose h*b) =
            (d+1).choose (h+1)*((h+1)*b) := by rw [←Nat.mul_assoc,Nat.add_one_mul_choose_eq,Nat.mul_assoc]
        _ ≤ 2^d * 4^h := Nat.mul_le_mul (next_half d h hd) ub
        _ = 2^(d+2*h) := by rw [pow_add,pow_mul]; rfl
        _ ≤ 2^(2*d) := Nat.pow_le_pow_right (by decide) (by unfold h;omega)
        _ = 4^d := by rw [pow_mul]; rfl

-- Scale a whole central block using the same B for all its entries.
-- The multiplier for the block is (a+d choose d)*B.
theorem exchange (a d i : ℕ) (hi : i ≤ d) :
    (2*a+d).choose (a+i) * (a+d).choose d * d.choose i =
    (2*a+d).choose a * (a+d).choose i * (a+d).choose (d-i) := by
  have first : (a+d).choose d * d.choose i =
      (a+d).choose (d-i) * (a+i).choose a := by
    rw [←Nat.choose_symm hi,Nat.choose_mul (show d-i ≤ d by omega),
        show a+d-(d-i)=a+i by omega,show d-(d-i)=i by omega, Nat.choose_symm_add]
  have second : (2*a+d).choose (a+i) * (a+i).choose a =
      (2*a+d).choose a * (a+d).choose i := by
    rw [Nat.choose_mul (show a≤a+i by omega),show 2*a+d-a=a+d by omega,
      show a+i-a=i by omega]
  rw [Nat.mul_assoc,first,←second]
  ring

theorem comparison (a d i : ℕ) (hi : i ≤ d) :
    (a+d).choose i * (a+d).choose (d-i) ≤ (a+2*d).choose d * d.choose i := by
  rw [Nat.choose_mul hi]
  exact Nat.mul_le_mul (Nat.choose_le_choose i (by omega))
    (Nat.choose_le_choose (d-i) (by omega))

def middle (a d : ℕ) := ∑ i ∈ range (d+1), (2*a+d).choose (a+i)

theorem middle_pos (a d : ℕ) : 0 < middle a d := by
  unfold middle
  exact lt_of_lt_of_le (Nat.choose_pos (by omega : a+0 ≤ 2*a+d))
    (single_le_sum (f:=fun i => (2*a+d).choose (a+i)) (fun i _ => Nat.zero_le _) (by simp))

theorem compressed (a d : ℕ) :
    ∃ M T : ℕ, 0 < M ∧ 0 < T ∧ middle a d * M = (2*a+d).choose a * T ∧
    T ≤ 4^d * (a+2*d).choose d := by
  obtain ⟨B,hB,div,upper⟩ := common_row d
  let M := (a+d).choose d * B
  let C := (2*a+d).choose a
  let G := (a+2*d).choose d
  have hm : 0 < M := Nat.mul_pos (Nat.choose_pos (by omega)) hB
  have hc : 0 < C := Nat.choose_pos (by omega)
  have term (i : ℕ) (hi : i ≤ d) :
      C ∣ (2*a+d).choose (a+i) * M ∧ (2*a+d).choose (a+i) * M ≤ C*G*B := by
    obtain ⟨t,et⟩ := div i hi
    unfold M C G
    rw [et,←Nat.mul_assoc,←Nat.mul_assoc,exchange _ _ _ hi]
    constructor
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _) _
    · rw [Nat.mul_assoc ((2*a+d).choose a) ((a+d).choose i)]
      calc
        _ ≤ (2*a+d).choose a * ((a+2*d).choose d * d.choose i) * t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (comparison a d i hi))
        _ = _ := by ring
  have dv : C ∣ middle a d * M := by
    unfold middle
    rw [sum_mul]
    exact dvd_sum (fun i h => (term i (by have := mem_range.mp h;omega)).1)
  obtain ⟨T,e⟩ := dv
  have ht : 0 < T := Nat.pos_of_mul_pos_left (show 0 < C*T by rw [←e]; exact Nat.mul_pos (middle_pos _ _) hm)
  refine ⟨M,T,hm,ht,e,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hc
  rw [←e]
  calc
    _ = ∑ i ∈ range (d+1), (2*a+d).choose (a+i) * M := by rw [middle,sum_mul]
    _ ≤ ∑ _i ∈ range (d+1), C*G*B := sum_le_sum (fun i h => (term i (by have := mem_range.mp h; omega)).2)
    _ = C * ((d+1)*B*G) := by rw [sum_const,card_range,smul_eq_mul];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ upper)

end Window.Center
