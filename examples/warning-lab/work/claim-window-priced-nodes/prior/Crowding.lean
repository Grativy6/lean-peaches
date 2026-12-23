import MonicSamples
noncomputable section
namespace Window.OddSurvey
open Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {n x y v q k : ℕ} {s : Finset ℕ}

def apart (x y : ℕ) := (x-y)+(y-x)
def common (x y : ℕ) := (apart x y).trailingZeros

theorem common_price (h : x≠y) :
    (2:R)^(common x y)∣(x:R)-y ∧ (x:R)-y∣(2:R)^(common x y) := by
  have pos : 0 < apart x y := by unfold apart;omega
  have dep := true_depth pos
  have a := (cast_dvd _ _).mpr dep.1
  have b := small_dvd _ _ dep.2
  unfold common
  rcases le_total y x with ge|ge
  · rw [show apart x y=x-y by unfold apart;omega] at a b ⊢
    rw [Nat.cast_sub ge] at a b
    exact ⟨a,b⟩
  · rw [show apart x y=y-x by unfold apart;omega] at a b ⊢
    rw [Nat.cast_sub ge] at a b
    rw [←neg_sub (y:R) x,dvd_neg,neg_dvd]
    exact ⟨a,b⟩

theorem mismatch (ne : ¬ x ≡ y [MOD 2^(q+1)]) : (x:R)-y ∣ (2:R)^q := by
  have h := common_price (show x≠y by rintro rfl;exact ne (Nat.ModEq.refl _))
  have l : common x y≤q := by
    by_contra! bad
    exact ne ((cast_same _ _ _).mp (dvd_trans (pow_dvd_pow _ bad) h.1))
  exact dvd_trans h.2 (pow_dvd_pow _ l)

theorem extra_cost (nonempty : s.Nonempty) (price : ∀ i∈s, differences s i∣(2:R)^v)
    (miss : ∀ i∈s, ¬ n≡i [MOD 2^(q+1)]) :
    ∀ j∈insert n s, differences (insert n s) j∣(2:R)^(q+v) := by
  have outside : n∉s := fun a => miss n a (Nat.ModEq.refl _)
  have distinct (i) (hi : i ∈ s) : n ≠ i := by rintro rfl;contradiction
  intro j hj
  rw [pow_add]
  rcases mem_insert.mp hj with rfl|old
  · obtain ⟨a,ha,best⟩ := exists_max_image s (common j) nonempty
    have den : (∏ i ∈ s.erase a, ((j:R)-i))∣differences s a := by
      apply Finset.prod_dvd_prod_of_dvd
      intro i hi
      have l := mem_of_mem_erase hi
      have c := common_price (distinct i l)
      have d := common_price (distinct a ha)
      have m := dvd_trans c.2 (dvd_trans (pow_dvd_pow _ (best i l)) d.1)
      simpa using dvd_sub (dvd_refl ((j:R)-i)) m
    rw [differences,erase_insert outside,←mul_prod_erase s _ ha]
    exact mul_dvd_mul (mismatch (miss a ha)) (dvd_trans den (price a ha))
  · have ne := distinct j old
    rw [differences,erase_insert_of_ne ne,prod_insert (by simp [outside])]
    exact mul_dvd_mul (mismatch (fun h => miss j old h.symm)) (price j old)

theorem covered_by {F : R[X]} (mono : F.Monic) (count : s.card=F.natDegree)
    (pos : s.Nonempty) (price : ∀ i∈s, differences s i∣(2:R)^v)
    (checked : ∀ i∈s, (2:R)^(q+1+v)∣F.eval (i:R))
    (deep : (2:R)^(q+1+v)∣F.eval (n:R)) : ∃ i∈s, n≡i [MOD 2^(q+1)] := by
  by_contra! miss
  have outside : n∉s := fun a => miss n a (Nat.ModEq.refl _)
  apply too_many mono (insert n s) (by rw [card_insert_of_notMem outside,count])
  intro j hj
  have h : (2:R)^(q+1+v)∣F.eval (j:R) := by
    rcases mem_insert.mp hj with rfl|m
    · exact deep
    · exact checked j m
  rw [show q+1+v=q+v+1 by omega,pow_succ'] at h
  exact dvd_trans (mul_dvd_mul_left _ (extra_cost pos price miss j hj)) h

end Window.OddSurvey
