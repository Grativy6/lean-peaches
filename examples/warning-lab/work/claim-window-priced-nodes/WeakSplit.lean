import WeightedFormula
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {i j x y B : ℕ} {F : R[X]} {d : ℕ → ℕ}

/-- Two classes may meet at the last shared bit. -/
def Room (s : Finset ℕ) (B : ℕ) := ∀ i∈s, ∀ j∈s.erase i, rent s i+common i j≤B

def lengths (s : Finset ℕ) (B i : ℕ) := B-rent s i

theorem Room.enough (h : Room s B) (hi : i∈s) : rent s i≤B := by
  by_cases f : (s.erase i).Nonempty
  · obtain ⟨j,hj⟩ := f
    have := h i hi j hj;omega
  · rw [rent,not_nonempty_iff_eq_empty.mp f,sum_empty]
    omega

theorem Room.member (h : Room s B) (hi : i∈s)
    (hj : j∈s.erase i) (a : R) (p : (2:R)^lengths s B i∣a) : (i:R)-j∣a := by
  have t := h i hi j hj
  exact dvd_trans (common_price (mem_erase.mp hj).1.symm).2
    (dvd_trans (pow_dvd_pow _ (by unfold lengths;omega)) p)

theorem neighbor_pay (a : ℕ) (cover : ∀ j∈s, (i:R)-j∣(a:R)-i) :
    (∏ j∈s, ((i:R)-j)) ∣ (rootsAt s).eval (a:R) := by
  rw [product_at]
  apply prod_dvd_prod_of_dvd
  intro j hj
  simpa using dvd_add (cover _ hj) (dvd_refl ((i:R)-j))

theorem pays_denominator (h : Room s B) (hi : i∈s) (same : x≡i [MOD 2^lengths s B i]) :
    differences s i ∣ (withoutNode s i).eval (x:R) :=
  neighbor_pay x fun _ hj => h.member hi hj _ ((cast_same ..).mpr same)

theorem pays_factor (h : Room s B) (hi : i∈s) (same : x≡i [MOD 2^lengths s B i]) :
    (2:R)^B∣(rootsAt s).eval (x:R) := by
  have eq : lengths s B i+rent s i=B := Nat.sub_add_cancel (h.enough hi)
  rw [remove_one hi,←eq,pow_add]
  exact mul_dvd_mul ((cast_same ..).mpr same)
    (dvd_trans (rent_exact s i).1 (pays_denominator h hi same))

theorem Room.recover (h : Room s B) (hi : i∈s) (same : x≡i [MOD 2^lengths s B i])
    (hj : j∈s) (w : R) (paid : (2:R)^lengths s B j∣w) :
    (2:R)^B ∣ w*(withoutNode s j).eval (x:R) := by
  by_cases eq : i=j
  · subst j
    have e : lengths s B i+rent s i=B := Nat.sub_add_cancel (h.enough hi)
    have v := dvd_trans (rent_exact s i).1 (pays_denominator h hi same)
    rw [←e,pow_add];exact mul_dvd_mul paid v
  have i' : i∈s.erase j := mem_erase.mpr ⟨eq,hi⟩
  have j' : j∈s.erase i := mem_erase.mpr ⟨Ne.symm eq,hj⟩
  have member (k : ℕ) (hk : k∈s.erase i) : (i:R)-k ∣ (x:R)-i :=
    h.member hi hk _ ((cast_same ..).mpr same)
  have pair := h.member hj i' w paid
  rw [←neg_sub (i:R) j,neg_dvd] at pair
  have reduced : (∏ k∈(s.erase i).erase j, ((i:R)-k)) ∣
      (rootsAt ((s.erase i).erase j)).eval (x:R) :=
    neighbor_pay x fun k hk => member k (mem_of_mem_erase hk)
  have v : differences s i∣w*(rootsAt ((s.erase i).erase j)).eval (x:R) := by
    rw [differences,←mul_prod_erase _ _ j']
    exact mul_dvd_mul pair reduced
  have l : (withoutNode s j).eval (x:R) = ((x:R)-i)*(rootsAt ((s.erase i).erase j)).eval (x:R) := by
    change (rootsAt (s.erase j)).eval _=_
    rw [remove_one i',erase_right_comm];rfl
  have e : lengths s B i+rent s i=B := Nat.sub_add_cancel (h.enough hi)
  rw [l,mul_left_comm,←e,pow_add]
  exact mul_dvd_mul ((cast_same ..).mpr same) (dvd_trans (rent_exact s i).1 v)

theorem low_iff (mono : F.Monic) (deg : F.natDegree=s.card) (pos : s.Nonempty)
    (samples : ∀ i∈s, Passes F B i) (h : Room s B) (n : ℕ) :
    Passes F B n ↔ Observed s (lengths s B) n := by
  refine ⟨free_cover mono deg pos samples,?_⟩
  have paid : Funded F s (lengths s B) := by
    intro i hi
    rw [lengths,Nat.add_sub_of_le (h.enough hi)]
    exact samples i hi
  obtain ⟨w,W,E⟩ := formula mono deg pos paid
  rintro ⟨i,hi,e⟩
  rw [Passes,E,eval_add,adjust,eval_finsetSum]
  apply dvd_add (pays_factor h hi e)
  apply Finset.dvd_sum
  intro j hj
  rw [eval_mul,eval_C]
  exact h.recover hi e hj _ (W j hj)

end Window.Addresses
