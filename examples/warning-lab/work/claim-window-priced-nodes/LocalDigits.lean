import DifferenceProducts
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {i j d : ℕ} {a b c : R} {w : ℕ → R} {f : ℕ → ℕ} {F : R[X]}

theorem core_diff (A : Inside s c a) (B : Inside s c b) :
    ∃ z : R, Block.One z ∧
    (a-c)*distProd s a-(b-c)*distProd s b=(a-b)*distProd s c*z := by
  obtain ⟨z,oz,Z⟩ := A.unit
  obtain ⟨q,Q⟩ := paid_diff A B B
  refine ⟨_,oz.add (dvd_mul_right 2 q),?_⟩
  linear_combination Q+(a-b)*Z

theorem Inside.step (A : Inside (s.erase i) (i:R) a)
    (B : Inside (s.erase i) (i:R) b) (hi : i∈s) :
    ∃ z : R, Block.One z ∧
    (rootsAt s).eval a-(rootsAt s).eval b=(a-b)*differences s i*z := by
  rw [remove_one hi,remove_one hi]
  simpa only [withoutNode,eval_prod,eval_sub,eval_X,eval_C,distProd,differences] using
    core_diff A B

theorem cost_term (A : Inside (s.erase i) (i:R) a)
    (B : Inside (s.erase i) (i:R) b) (hi : i∈s) (hj : j∈s)
    (sep : Separated s f) (pay : (2:R)^(f j)∣w j) :
    2*((a-b)*differences s i)∣
      w j*((withoutNode s j).eval a-(withoutNode s j).eval b) := by
  by_cases equal : i=j
  · subst j
    have p := paid_diff A B (fun _ h => reaches (sep i hi) h _ pay)
    simpa only [withoutNode,eval_prod,eval_sub,eval_X,eval_C,distProd,differences] using p
  have i' : i∈s.erase j := mem_erase.mpr ⟨equal,hi⟩
  have j' : j∈s.erase i := mem_erase.mpr ⟨Ne.symm equal,hj⟩
  have high := reaches (sep j hj) i' _ pay
  rw [←neg_sub (i:R) j,mul_neg,neg_dvd] at high
  have sub : (s.erase j).erase i ⊆ s.erase i := by
    rw [erase_right_comm];exact erase_subset _ _
  obtain ⟨q,_,Q⟩ := (A.subset sub).step (B.subset sub) i'
  have denom : differences s i=((i:R)-j)*differences (s.erase j) i := by
    rw [differences,differences,←mul_prod_erase _ _ j',erase_right_comm]
  change _ ∣ w j*((rootsAt (s.erase j)).eval a-(rootsAt (s.erase j)).eval b)
  obtain ⟨r,H⟩ := high
  rw [denom,Q,H]
  exact ⟨r*q,by ring⟩

theorem correction (A : Inside (s.erase i) (i:R) a)
    (B : Inside (s.erase i) (i:R) b) (hi : i∈s)
    (sep : Separated s f) (pay : ∀ j∈s, (2:R)^(f j)∣w j) :
    2*((a-b)*differences s i) ∣ (adjust s w).eval a-(adjust s w).eval b := by
  rw [adjust,eval_finsetSum,eval_finsetSum,←sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  rw [eval_mul,eval_mul,eval_C,eval_C,←mul_sub]
  exact cost_term A B hi hj sep (pay _ hj)

theorem paid_slope (mono : F.Monic) (deg : F.natDegree=s.card)
    (fund : Funded F s f) (sep : Separated s f) (hi : i∈s)
    (A : Inside (s.erase i) (i:R) a) (B : Inside (s.erase i) (i:R) b) :
    ∃ z : R, Block.One z ∧ F.eval a-F.eval b=(a-b)*differences s i*z := by
  obtain ⟨w,pay,rep⟩ := formula mono deg ⟨_,hi⟩ fund
  obtain ⟨z,oz,Z⟩ := A.step B hi
  obtain ⟨q,Q⟩ := correction A B hi sep pay
  refine ⟨_,oz.add (dvd_mul_right 2 q),?_⟩
  rw [rep,eval_add,eval_add]
  linear_combination Z + Q

theorem inside (r : radius s i≤d) {x : ℕ} (a : x≡i [MOD 2^d]) :
    Inside (s.erase i) (i:R) (x:R) := fun _ h => reaches r h _ ((cast_same ..).mpr a)

theorem same_precision (mono : F.Monic) (deg : F.natDegree=s.card)
    (fund : Funded F s f) (sep : Separated s f) (hi : i∈s)
    (A : Inside (s.erase i) (i:R) a) (B : Inside (s.erase i) (i:R) b) (e : ℕ) :
    (2:R)^(rent s i+e) ∣ F.eval a-F.eval b ↔ (2:R)^e ∣ a-b := by
  obtain ⟨z,oz,Z⟩ := paid_slope mono deg fund sep hi A B
  rw [Z,oz.cancel,pow_add,mul_comm (a-b)]
  have p := rent_exact s i
  constructor
  · intro h
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ two_ne)).mp
      (dvd_trans h (mul_dvd_mul_right p.2 (a-b)))
  · exact fun h => mul_dvd_mul p.1 h

end Window.Addresses
