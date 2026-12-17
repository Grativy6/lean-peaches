import New.UpperBound.Divisibility.ChainDatumExpansion
import New.UpperBound.Size.ArchimedeanSize
import Mathlib.Tactic

/-! Adapted from the finite-translation study in Room B. For any
supported tuple, change its first translation without changing the
translated data. The two labels can then cancel on the full chain. -/
namespace PairedTerms
open New New.Data New.Space New.Parameters New.Seesaw New.stdLattice New.WeilData
  NumberField Real Finset Matrix
noncomputable section
variable {P : Parameters} (D : Data P)

def localOnly {E : Type} [Field E] [CMType E] {n : Type} (p : FinPlace E) (w : n → 𝔸f E) := idem {p} • w

abbrev Param (j : ℕ) := D.X (j+1) × D.X j → 𝔸f D.E

def datum (j : ℕ) (w : Param D j) : (D.homX j).finitePart :=
  (D.homX j).heisenbergFinPart w
    ⟨intVacuum (D.homX j), SMulMemClass.smul_mem _ (by simp)⟩

theorem nonempty : D.piNPlaces.Nonempty := by
  rw [← card_pos,D.card_piNPlaces]
  exact_mod_cast (show (0:ℝ) < D.f from HasLogBound.pos D)

def Coeff (θ : D.Twist) (x : D.Translations) :=
  IsAdmissibleCoeffs (D.admissibleTranslations (θ.normQ * D.N)) θ.normQ 1 (θ.Q = ∅)
    (exp (D.x^60)) (Finsupp.single x (1:ℂ))

theorem single_coeff {t : D.Translations} (good : t ∈ D.supportedTranslations D.N)
    (θ : D.Twist) : Coeff D θ t := by
  classical
  have origin : (0 : D.Translations) ∈ D.admissibleTranslations θ.normQ := fun _ ↦ zero_mem _
  have yes : t ∈ D.admissibleTranslations (θ.normQ * D.N) := by
    simpa only [zero_add] using D.add_mem_admissibleTranslations_mul_N origin good
  constructor
  · intro y h
    have e : y = t := mem_singleton.mp (Finsupp.support_single_subset h)
    exact e.symm ▸ yes
  · intro y
    simp only [Nat.cast_one,one_mul,Finsupp.single_apply]
    split <;> simp
  · intro _ σ
    simpa using (one_le_exp (by positivity : 0 ≤ D.x^60))

-- Match the finite-adele involution of the source's Heisenberg law.
attribute [local instance 2000] New.instStarRing𝔸f in
theorem order {E I : Type} [Field E] [CMType E] [WeilData E] [Fintype I] [DecidableEq I]
    {ε : I → ℤˣ} (V : Space E I ε) (x y : I → 𝔸f E) (integral : y ∈ stdLattice E I) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ,
       V.finHeisenbergOp (x + (k*n) • y) V.vacElem = V.finHeisenbergOp x V.vacElem := by
  let s := star traceOneAdele * (star y ⬝ᵥ x)
  have h : IsOfFinOrder (selfDualAddChar E s) := by
    rw [selfDualAddChar_apply]
    exact isOfFinOrder_ψf _
  obtain ⟨k,hk,hpow⟩ := h.exists_pow_eq_one
  refine ⟨k,hk,fun n ↦ ?_⟩
  have enabled : (k*n) • y ∈ stdLattice E _ := AddSubgroup.nsmul_mem _ integral _
  have comp := V.finHeisenbergOp_finHeisenbergOp x ((k*n) • y) V.vacElem
  rw [finHeisenbergOp_vacElem enabled] at comp
  have hphase : selfDualAddChar E (star traceOneAdele * (star ((k*n) • y) ⬝ᵥ x)) = 1 := by
    rw [star_nsmul,smul_dotProduct,mul_smul_comm,AddChar.map_nsmul_eq_pow,pow_mul,hpow,one_pow]
  exact ((one_smul ℂ _).symm.trans ((congrArg (fun z : ℂ ↦
    z • V.finHeisenbergOp (x + (k*n) • y) V.vacElem) hphase.symm).trans comp.symm))

theorem repeat_data (p : D.piNPlaces) (x : Param D 0) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ,
       datum D 0 (x + (k*n) • localOnly p.val 1) = datum D 0 x := by
  let y : Param D 0 := localOnly p.val 1
  have integral : y ∈ stdLattice D.E _ := mem_stdLattice.mpr fun i ↦ by simp [y,localOnly]
  obtain ⟨k,hk,h⟩ := order (D.homX 0) x y integral
  refine ⟨k,hk,fun n ↦ Subtype.ext ?_⟩
  let V := D.homX 0
  change V.finHeisenbergOp (x + (k*n) • y) (intVacuum V) = V.finHeisenbergOp x (intVacuum V)
  rw [intVacuum,map_smul,map_smul,h n]

def shiftFirst (p : D.piNPlaces) (x : D.Translations) (l : ℕ) : D.Translations :=
  Function.update x 0 (x 0 + l • localOnly p.val 1)

theorem distinct (p : D.piNPlaces) (x : D.Translations) :
    Function.Injective (fun l ↦ shiftFirst D p x l 0) := by
  intro l n eq
  simp only [shiftFirst,Function.update_self,add_right_inj] at eq
  let i : D.X 1 × D.X 0 := (.inr (),.inr ())
  have test := congrArg (evalAt p.val) (congrFun eq i)
  simp [localOnly,nsmul_eq_mul] at test
  exact test

theorem many (p : D.piNPlaces) (x : D.Translations) :
    ∃ k : ℕ, 0 < k ∧ ∀ n, D.translateDatum (shiftFirst D p x (k*n)) = D.translateDatum x := by
  obtain ⟨k,hk,e⟩ := repeat_data D p (x 0)
  refine ⟨k,hk,fun n ↦ ?_⟩
  funext j
  change datum D j (shiftFirst D p x (k*n) j) = datum D j (x j)
  by_cases same : j = 0
  · subst j
    rw [shiftFirst,Function.update_self]
    exact e n
  rw [shiftFirst,Function.update_of_ne same]

theorem preserved (p : D.piNPlaces) (x : D.Translations)
    (ok : x ∈ D.supportedTranslations D.N) (l : ℕ) :
    shiftFirst D p x l ∈ D.supportedTranslations D.N := by
  intro j i v h
  have ne : v ≠ p.val := fun eq ↦ h (eq.symm ▸ D.isSplitLevel_piNPlaces.natCast_level_mem _ p.property)
  by_cases same : j = 0
  · subst j
    simp [shiftFirst,localOnly,nsmul_eq_mul,ne,ok 0 i v h]
  simp [shiftFirst,same,ok j i v h]


open scoped Classical
variable {x y : D.Translations}
def difference (x y : D.Translations) : D.Translations →₀ ℂ :=
  Finsupp.single x 1 - Finsupp.single y 1

theorem first (ne : x ≠ y) : difference D x y x = 1 := by
  simp [difference,Finsupp.single_eq_of_ne ne]

theorem second (ne : x ≠ y) : difference D x y y = -1 := by
  simp [difference,Finsupp.single_eq_of_ne ne.symm]

theorem both (ne : x ≠ y) : (difference D x y).support = {x,y} := by
  ext z
  by_cases h : z = x
  · subst z
    simp [Finsupp.mem_support_iff,first D ne]
  by_cases e : z = y
  · subst z
    simp [Finsupp.mem_support_iff,second D ne]
  simp [Finsupp.mem_support_iff,difference,h,e,Finsupp.single_eq_of_ne]

theorem weak (ne : x ≠ y) (same : D.translateDatum x = D.translateDatum y)
    (sx : x ∈ D.supportedTranslations D.N) (sy : y ∈ D.supportedTranslations D.N)
    (θ : D.Twist) : IsWeakChainDatum θ (difference D x y) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro z hz
    rw [both D ne,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (single_coeff D sx θ).support_subset _ (by simp)
    exact (single_coeff D sy θ).support_subset _ (by simp)
  · intro z
    rw [difference,Finsupp.sub_apply,mul_sub]
    exact (integralAway θ.normQ).sub_mem ((single_coeff D sx θ).integral z)
      ((single_coeff D sy θ).integral z)
  · intro _ σ
    have big : 1 ≤ D.x := D.le_of_hasLogBound
    have h : 1 ≤ D.x^60 := one_le_pow₀ big
    simp only [Finsupp.sum,both D ne,sum_pair ne,first D ne,second D ne,map_neg,map_one,
      norm_neg,norm_one]
    linarith only [h,add_one_le_exp (D.x^60)]
  intro a _ β
  simp [both D ne,sum_pair ne,first D ne,second D ne,same]

theorem balance (ne : x ≠ y) (same : D.translateDatum x = D.translateDatum y)
    (θ : D.TameChar) : restrictedChain θ (difference D x y) = 0 := by
  simp [restrictedChain,chainCombination,Finsupp.sum,both D ne,sum_pair ne,first D ne,
    second D ne,same]

/-- The conclusion holds term by term for every starting tuple.
In particular a lower bound on one term alone cannot rule out cancellation. -/
theorem cancel_at (x : D.Translations) (sx : x ∈ D.supportedTranslations D.N) :
    ∃ y : D.Translations, x 0 ≠ y 0 ∧ D.translateDatum x = D.translateDatum y ∧
      difference D x y x = 1 ∧ difference D x y y = -1 ∧
      (∀ θ : D.Twist, IsWeakChainDatum θ (difference D x y)) ∧
      ∀ θ : D.TameChar, restrictedChain θ (difference D x y) = 0 := by
  obtain ⟨w,hw⟩ := nonempty D
  let p : D.piNPlaces := ⟨w,hw⟩
  obtain ⟨k,hk,agree⟩ := many D p x
  let y := shiftFirst D p x (k*1)
  have old : shiftFirst D p x 0 0 = x 0 := by simp [shiftFirst]
  have diff : x 0 ≠ y 0 := by
    rw [← old]
    exact (distinct D p x).ne (by omega : (0:ℕ) ≠ k*1)
  have ne : x ≠ y := fun eq ↦ diff (congrFun eq 0)
  have same : D.translateDatum x = D.translateDatum y := (agree 1).symm
  exact ⟨y,diff,same,first D ne,second D ne,
    weak D ne same sx (preserved D p x sx _),balance D ne same⟩
end
end PairedTerms
