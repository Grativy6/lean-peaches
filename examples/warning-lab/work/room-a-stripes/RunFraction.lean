import RunNumbers

noncomputable section
namespace Stripes.RunMass
open Finset

abbrev Index := Sigma (fun _ : ℕ => ℕ)
def indices (N : ℕ) : Finset Index := (range N).sigma (fun n => Ico 3 n)
def term (n p : ℕ) : ℝ := (rate n p:ℝ)/2^depth n p
def layer (n : ℕ) : ℝ := ∑ p ∈ Ico 3 n, term n p
def subtotal (N : ℕ) : ℝ := ∑ n ∈ range N, layer n

variable {n p N : ℕ} {i : Index}

theorem inside (mem : i ∈ indices N) : i.fst < N ∧ 3 ≤ i.snd ∧ i.snd < i.fst :=
  ⟨mem_range.mp (mem_sigma.mp mem).1,mem_Ico.mp (mem_sigma.mp mem).2⟩

theorem size_bound (N : ℕ) : (indices N).card ≤ N^2 := by
  rw [indices,card_sigma]
  have each : ∀ n ∈ range N, (Ico 3 n).card ≤ N := by
    intro n hn
    rw [Nat.card_Ico]
    have := mem_range.mp hn
    omega
  have := sum_le_card_nsmul _ _ _ each
  simpa [sq,smul_eq_mul] using this

theorem small_rate (mem : i ∈ indices N) : rate i.fst i.snd ≤ 6 := by
  obtain ⟨_,a,b⟩ := inside mem
  rcases (span a b).2.2 with h|h <;> omega

theorem by_index (N : ℕ) :
    subtotal N=∑ i ∈ indices N, term i.fst i.snd := by
  rw [indices,sum_sigma]
  rfl

theorem nonnegative (n : ℕ) : 0 ≤ layer n := by
  unfold layer
  apply sum_nonneg
  intro i _
  unfold term
  positivity

theorem later (start : 4 ≤ n) : subtotal n < subtotal (n+1) := by
  rw [subtotal,subtotal,sum_range_succ]
  apply lt_add_of_pos_right
  apply sum_pos' (fun i _ => by unfold term;positivity)
  have : 0 < rate n 3 := by have := (span (by decide : 3 ≤ 3) start).2.2;omega
  exact ⟨3,mem_Ico.mpr ⟨le_rfl,start⟩,by unfold term;positivity⟩

theorem monotone : Monotone subtotal := by
  apply monotone_nat_of_le_succ
  intro n
  rw [subtotal,subtotal,sum_range_succ]
  exact le_add_of_nonneg_right (nonnegative _)

/-- Compute an exact fraction without materializing all 259-bit
    allowance words. The small word witnesses already fix the depths. -/
def numerator : ℕ :=
  ∑ n ∈ range 10, ∑ p ∈ Ico 3 n, tabCount n p * 2^(259-tabDepth n p)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem tab_bounded : ∀ n p : Fin 10, 3 ≤ p.val → p.val < n.val →
    tabDepth n.val p.val ≤ 259 := by decide +kernel

theorem tab_exact : numerator=
  44865569525344283615172159977870198379109491308042372402743164184844157595782 := by
  decide +kernel

theorem first_six : subtotal 10=
    22432784762672141807586079988935099189554745654021186201371582092422078797891 /
      (2:ℝ)^258 := by
  have common : subtotal 10*2^259=(numerator:ℝ) := by
    rw [subtotal,numerator,Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [layer,Nat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro j hj
    obtain ⟨low,high⟩ := mem_Ico.mp hj
    have short := mem_range.mp hi
    obtain ⟨d,c⟩ := measured low high (by omega)
    have fit : tabDepth i j ≤ 259 := tab_bounded ⟨i,short⟩ ⟨j,by omega⟩ low high
    rw [term,d,c,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_mul_eq_mul_div]
    apply (div_eq_iff (by positivity)).mpr
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel fit]
  rw [tab_exact,pow_succ (2:ℝ) 258,← mul_assoc] at common
  apply (eq_div_iff (by positivity : (2:ℝ)^258 ≠ 0)).mpr
  apply mul_right_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [common]
  norm_num

end Stripes.RunMass
