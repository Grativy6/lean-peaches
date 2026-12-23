import NodePrice
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

def Funded (F : R[X]) (s : Finset ℕ) (d : ℕ → ℕ) :=
  ∀ i ∈ s, Passes F (rent s i+d i) i

def Separated (s : Finset ℕ) (d : ℕ → ℕ) :=
  ∀ i ∈ s, radius s i≤d i

def Observed (s : Finset ℕ) (d : ℕ → ℕ) (n : ℕ) :=
  ∃ i∈s, n≡i [MOD 2^(d i)]

variable {s : Finset ℕ} {i j n B : ℕ} {d : ℕ → ℕ} {F : R[X]}

theorem variable_cover (mono : F.Monic) (deg : F.natDegree=s.card)
    (pos : s.Nonempty) (paid : Funded F s d) (enough : ∀ i ∈ s, rent s i+d i≤B)
    (read : Passes F B n) : Observed s d n := by
  unfold Observed
  by_contra! miss
  have outside : n∉s := fun a => miss n a (Nat.ModEq.refl _)
  have away (i) (a : i∈s) : 2*((n:R)-i) ∣ (2:R)^(d i) := by
    have ne : n≠i := fun e => outside (e.symm ▸ a)
    have m := miss i a
    rw [pair_iff ne] at m
    apply dvd_trans _ (pow_dvd_pow _ (show common n i+1 ≤ d i by omega))
    rw [pow_succ']
    exact mul_dvd_mul_left _ (common_price ne).2
  apply too_many mono (insert n s) (by rw [card_insert_of_notMem outside,deg])
  intro j hj
  rcases mem_insert.mp hj with rfl|old
  · obtain ⟨a,ha,best⟩ := exists_max_image s (common j) pos
    have den : (∏ i ∈ s.erase a, ((j:R)-i))∣differences s a := by
      apply Finset.prod_dvd_prod_of_dvd
      intro i hi
      have l := mem_of_mem_erase hi
      have c := common_price (show j≠i by rintro rfl;contradiction)
      have p := common_price (show j≠a by rintro rfl;contradiction)
      have m := dvd_trans c.2 (dvd_trans (pow_dvd_pow _ (best i l)) p.1)
      simpa using dvd_sub (dvd_refl ((j:R)-i)) m
    apply dvd_trans _ read
    apply dvd_trans _ (pow_dvd_pow _ (enough a ha))
    rw [differences,erase_insert outside,←mul_prod_erase s _ ha,←mul_assoc,pow_add,
      mul_comm ((2:R)^(rent s a))]
    exact mul_dvd_mul (away a ha) (dvd_trans den (rent_exact s a).2)
  · have ne : n≠j := by rintro rfl;contradiction
    apply dvd_trans _ (paid j old)
    rw [differences,erase_insert_of_ne ne,prod_insert (by simp [outside]),
       ←mul_assoc,pow_add,mul_comm ((2:R)^(rent s j))]
    exact mul_dvd_mul (by rw [←neg_sub (n:R) j,mul_neg,neg_dvd];exact away j old)
      (rent_exact s j).2

theorem free_cover (mono : F.Monic) (deg : F.natDegree=s.card)
    (pos : s.Nonempty) (samples : ∀ i∈s, Passes F B i)
    (read : Passes F B n) : Observed s (fun i => B-rent s i) n := by
  by_cases h : ∀ i ∈ s, rent s i≤B
  · refine variable_cover mono deg pos ?_ ?_ read
    · intro i hi
      rw [Nat.add_sub_of_le (h i hi)]
      exact samples i hi
    · intro i hi
      exact le_of_eq (Nat.add_sub_of_le (h i hi))
  push Not at h
  obtain ⟨a,ha,high⟩ := h
  refine ⟨a,ha,?_⟩
  simp [Nat.ModEq,Nat.mod_one,show B-rent s a=0 by omega]

end Window.Addresses
