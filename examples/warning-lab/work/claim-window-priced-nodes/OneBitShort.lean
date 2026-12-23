import ExactProfiles
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {i j x b d : ℕ} {f t : ℕ → ℕ}

/-- A center shifted by half the declared cell spacing. -/
def shifted (s : Finset ℕ) (i b : ℕ) : R[X] :=
  (X-C ((i:R)+2^b))*withoutNode s i

theorem shifted_shape (hi : i∈s) (b : ℕ) :
    (shifted s i b).Monic ∧ (shifted s i b).natDegree=s.card := by
  have m : (withoutNode s i).Monic := monic_prod_X_sub_C _ _
  rw [shifted]
  refine ⟨(monic_X_sub_C _).mul m,?_⟩
  rw [natDegree_mul (monic_X_sub_C _).ne_zero m.ne_zero,natDegree_X_sub_C,withoutNode,
    natDegree_finsetProd_X_sub_C_eq_card,card_erase_of_mem hi]
  have h := card_pos.mpr (show s.Nonempty from ⟨_,hi⟩)
  omega

theorem shifted_other (hj : j∈s) (ne : i≠j) (b : ℕ) :
    (shifted s i b).eval (j:R)=0 := by
  rw [shifted,eval_mul,eval_ne hj ne,mul_zero]

theorem shifted_center (s : Finset ℕ) (i b : ℕ) :
    Passes (shifted s i b) (rent s i+b) i := by
  rw [Passes,shifted,eval_mul,eval_sub,eval_X,eval_C,eval_eq,
      show (i:R)-(i+2^b)=-(2:R)^b by ring,pow_add,mul_comm (_^rent s i)]
  exact mul_dvd_mul (dvd_neg.mpr (dvd_refl _)) (rent_exact s i).1

theorem shifted_empty (sep : radius s i≤b+1) (eq : x≡i [MOD 2^(b+1)]) :
    ¬Passes (shifted s i b) (rent s i+(b+1)) x := by
  obtain ⟨z,oz,E⟩ := (inside sep eq).unit
  have H : (withoutNode s i).eval (x:R)=differences s i*z := by
    simpa only [withoutNode,differences,distProd,eval_prod,eval_sub,eval_X,eval_C] using E
  rw [Passes,shifted,eval_mul,eval_sub,eval_X,eval_C,H,←mul_assoc,oz.cancel,pow_add]
  intro bad
  have m := dvd_trans bad (mul_dvd_mul_left ((x:R)-(i+2^b)) (rent_exact s i).2)
  rw [mul_comm ((x:R)-(i+2^b)),mul_dvd_mul_iff_left (pow_ne_zero _ two_ne)] at m
  have v := dvd_sub ((cast_same ..).mpr eq) m
  rw [show (x:R)-i-(x-(i+2^b))=2^b by ring,pow_succ] at v
  have u := (mul_dvd_mul_iff_left (pow_ne_zero b two_ne)).mp
    (show (2:R)^b*2∣2^b*1 by simpa only [mul_one] using v)
  exact (show Block.One (1:R) by simp [Block.One]).nodiv u

def Sampled (F : R[X]) (s : Finset ℕ) (t : ℕ → ℕ) := ∀ i∈s, Passes F (t i) i

def Keeps (s : Finset ℕ) (f t : ℕ → ℕ) (B : ℕ) :=
  ∀ F : R[X], F.Monic → F.natDegree=s.card → Sampled F s t →
    ∀ i∈s, ∃ n : ℕ, n≡i [MOD 2^(f i)] ∧ Passes F B n

/-- For all monic polynomials of the given degree the budget is sharp at every node. -/
theorem exact_budget (sep : Separated s f) {B : ℕ}
    (high : ∀ i∈s, rent s i+f i≤B) :
    Keeps s f t B ↔ ∀ i∈s, rent s i+f i≤t i := by
  constructor
  · intro safe i hi
    by_contra! miss
    have pos : 0 < f i := by
      by_contra! zero
      have e : s.erase i=∅ := by
        by_contra ne
        obtain ⟨j,hj⟩ := ne_empty_iff_nonempty.mp ne
        have := reach (sep i hi) hj
        omega
      rw [rent,e,sum_empty] at miss
      omega
    obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have check : Sampled (shifted s i b) s t := by
      intro j hj
      by_cases h : i=j
      · subst j
        exact dvd_trans (pow_dvd_pow _ (by omega : t i≤rent s i+b)) (shifted_center s i b)
      rw [Passes,shifted_other hj h];exact dvd_zero _
    obtain ⟨x,hx,deep⟩ := safe _ (shifted_shape hi b).1 (shifted_shape hi b).2 check i hi
    have lo := high i hi
    have r := sep i hi
    rw [e] at hx lo r
    exact shifted_empty r hx (dvd_trans (pow_dvd_pow _ lo) deep)
  · intro all F mono deg checked i hi
    have fund : Funded F s f := fun j hj =>
      dvd_trans (pow_dvd_pow _ (all _ hj)) (checked j hj)
    have recd : Record F s f := ⟨mono,deg,fund,sep⟩
    obtain ⟨a,b,_⟩ := recd.address_ok hi (high i hi)
    exact ⟨_,a,b⟩

end Window.Addresses
