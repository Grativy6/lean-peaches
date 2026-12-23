import UniformGap

/- The central block is symmetric. Clearing denominators for its
   first half also clears them for the reflected half. -/
namespace Window.Center
open Finset

theorem half_exchange (a d t i : ℕ) (hi : i ≤ t) :
    (2*a+d).choose (a+i) * (a+t).choose t * t.choose i =
    (2*a+d).choose a * (a+d).choose i * (a+t).choose (t-i) := by
  have first : (a+t).choose t * t.choose i =
      (a+t).choose (t-i) * (a+i).choose a := by
    rw [←Nat.choose_symm hi,Nat.choose_mul (show t-i ≤ t by omega),
        show a+t-(t-i)=a+i by omega,show t-(t-i)=i by omega, Nat.choose_symm_add]
  have second : (2*a+d).choose (a+i) * (a+i).choose a =
      (2*a+d).choose a * (a+d).choose i := by
    rw [Nat.choose_mul (show a≤a+i by omega),show 2*a+d-a=a+d by omega,
      show a+i-a=i by omega]
  rw [Nat.mul_assoc,first,←second]
  ring

theorem half_comparison (a d t i : ℕ) (hi : i ≤ t) (ht : 2*t ≤ d) :
    (a+d).choose i * (a+t).choose (t-i) ≤ (a+d).choose t * t.choose i := by
  rw [Nat.choose_mul hi]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

theorem half_block (a d : ℕ) :
    ∃ M T : ℕ, 0 < M ∧ 0 < T ∧ middle a d * M = (2*a+d).choose a * T ∧
    T ≤ 2^(d+1) * (a+d).choose (d/2) := by
  let t := d/2
  obtain ⟨B,hB,div,upper⟩ := common_row t
  let M := (a+t).choose t * B
  let C := (2*a+d).choose a
  let G := (a+d).choose t
  have hm : 0 < M := Nat.mul_pos (Nat.choose_pos (by omega)) hB
  have hc : 0 < C := Nat.choose_pos (by omega)
  have half (i : ℕ) (hi : i ≤ t) :
      C ∣ (2*a+d).choose (a+i) * M ∧ (2*a+d).choose (a+i) * M ≤ C*G*B := by
    obtain ⟨v,ev⟩ := div i hi
    unfold M C G
    rw [ev,←Nat.mul_assoc,←Nat.mul_assoc,half_exchange _ _ _ _ hi]
    constructor
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _) _
    · rw [Nat.mul_assoc ((2*a+d).choose a) ((a+d).choose i)]
      calc
        _ ≤ (2*a+d).choose a * ((a+d).choose t * t.choose i) * v :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (half_comparison _ _ _ _ hi (by unfold t;omega)))
        _ = _ := by ring
  have term (i : ℕ) (hi : i ≤ d) :
      C ∣ (2*a+d).choose (a+i) * M ∧ (2*a+d).choose (a+i) * M ≤ C*G*B := by
    by_cases lo : i ≤ t
    · exact half i lo
    have h := half (d-i) (by unfold t at lo ⊢;omega)
    rw [show a+(d-i)=2*a+d-(a+i) by omega, Nat.choose_symm (by omega)] at h
    exact h
  have dv : C ∣ middle a d * M := by
    unfold middle
    rw [sum_mul]
    exact dvd_sum (fun i h => (term i (by have := mem_range.mp h;omega)).1)
  obtain ⟨T,e⟩ := dv
  have ht : 0 < T := Nat.pos_of_mul_pos_left (show 0 < C*T by rw [←e]; exact Nat.mul_pos (middle_pos _ _) hm)
  have bound : (d+1)*B ≤ 2^(d+1) := by
    calc
      _ ≤ 2*(t+1)*B := Nat.mul_le_mul_right _ (by unfold t;omega)
      _ ≤ 2*4^t := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 2 upper
      _ = 2^(1+2*t) := by rw [pow_add,pow_one,pow_mul];rfl
      _ ≤ 2^(d+1) := Nat.pow_le_pow_right (by decide) (by unfold t;omega)
  refine ⟨M,T,hm,ht,e,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hc
  rw [← e]
  calc
    _ = ∑ i ∈ range (d+1), (2*a+d).choose (a+i) * M := by rw [middle,sum_mul]
    _ ≤ ∑ _i ∈ range (d+1), C*G*B := sum_le_sum (fun i h => (term i (by have := mem_range.mp h;omega)).2)
    _ = C * ((d+1)*B*G) := by rw [sum_const,card_range,smul_eq_mul];ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ bound)

theorem half_obstruction (a d e : ℕ) (ha : 0<a) (dv : 2^e ∣ middle a d) :
    2^e ≤ (2*a+d) * (2^(d+1) * (a+d).choose (d/2)) := by
  obtain ⟨M,T,_,ht,eq,bound⟩ := half_block a d
  have h : 2^e ∣ (2*a+d).choose a * T := by
    rw [←eq]
    exact dvd_mul_of_dvd_left dv _
  exact Nat.le_trans (two_bound _ _ _ T (by omega) (by omega) ht h)
    (Nat.mul_le_mul_left _ bound)

end Window.Center
