import WeakSplit
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

def distProd (s : Finset ℕ) (a : R) := ∏ j ∈ s, (a-(j:R))
def Inside (s : Finset ℕ) (c a : R) := ∀ j∈s, 2*(c-j) ∣ a-c

variable {s : Finset ℕ} {i j x y : ℕ} {a b c w : R} {d : ℕ → ℕ}

theorem Inside.subset {t : Finset ℕ} (h : Inside s c a) (sub : t⊆s) :
    Inside t c a := fun j hj => h j (sub hj)

theorem factor_odd (h : 2*(c-a)∣b-c) : ∃ z : R, Block.One z ∧ b-a=(c-a)*z := by
  obtain ⟨r,e⟩ := h
  exact ⟨1+2*r,⟨r,by ring⟩,by linear_combination e⟩

theorem Inside.unit (p : Inside s c a) :
    ∃ z : R, Block.One z ∧ distProd s a=distProd s c*z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp [Block.One],by simp [distProd]⟩
  | @insert j s hj ih =>
    obtain ⟨z,oz,e⟩ := ih (p.subset (subset_insert _ _))
    obtain ⟨v,ov,h⟩ := factor_odd (p j (mem_insert_self _ _))
    refine ⟨_,ov.mul oz,?_⟩
    rw [distProd,distProd,prod_insert hj,prod_insert hj,h]
    unfold distProd at e
    rw [e];ring

theorem Inside.div (p : Inside s c a) : distProd s c∣distProd s a := by
  obtain ⟨z,_,e⟩ := p.unit
  exact ⟨z,e⟩

theorem product_diff (A : Inside s c a) (B : Inside s c b)
    (h : ∀ j∈s, c-j∣w) :
    (a-b)*distProd s c ∣ w*(distProd s a-distProd s b) := by
  induction s using Finset.induction_on with
  | empty => simp [distProd]
  | @insert j s hj ih =>
    have l := subset_insert j s
    have v := ih (A.subset l) (B.subset l) (fun k hk => h k (l hk))
    have u := (A.subset l).div
    have m : (c-j)∣b-j := (factor_odd (B j (mem_insert_self _ _))).elim fun z hz =>
      ⟨z,hz.2⟩
    have e : (a-b)*((c-j)*distProd s c) ∣ (a-b)*(w*distProd s a) :=
      mul_dvd_mul_left _ (mul_dvd_mul (h j (mem_insert_self _ _)) u)
    have f : (a-b)*((c-j)*distProd s c) ∣ (b-j)*(w*(distProd s a-distProd s b)) := by
      rw [mul_left_comm (a-b)]
      exact mul_dvd_mul m v
    have add (t : R) : distProd (insert j s) t = (t-j)*distProd s t :=
      prod_insert hj
    rw [add,add,add]
    convert dvd_add e f using 1
    ring

theorem paid_diff (A : Inside s c a) (B : Inside s c b) (pay : ∀ j∈s, 2*(c-j)∣w) :
    2*((a-b)*distProd s c) ∣ w*(distProd s a-distProd s b) := by
  by_cases e : s.Nonempty
  · obtain ⟨j,hj⟩ := e
    obtain ⟨q,Q⟩ := pay j hj
    have f (k : ℕ) (hk : k∈s) : c-k∣(c-j)*q := by
      apply (mul_dvd_mul_iff_left two_ne).mp
      rw [←mul_assoc,←Q]
      exact pay k hk
    obtain ⟨v,V⟩ := product_diff A B f
    refine ⟨v,?_⟩
    linear_combination 2*V+(distProd s a-distProd s b)*Q
  · rw [not_nonempty_iff_eq_empty.mp e];simp [distProd]

end Window.Addresses
