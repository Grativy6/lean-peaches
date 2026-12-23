import OnePrime

noncomputable section
namespace Window.Settling
open Polynomial Window.Census

theorem test_of_no_square {k : ℕ}
    (exclude : ∀ g : ℤ[X], g.Monic → 0 < g.natDegree → ¬g^2 ∣ cleared k) :
    testNumber k 0 ≠ 0 := by
  let φ := algebraMap ℤ ℚ
  let f := (cleared k).map φ
  let g := (cleared k).derivative.map φ
  have c : IsCoprime f g := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero]
    intro A _ _ _ x
    let _ : CharZero A := Algebra.charZero_of_charZero ℚ A
    unfold f g φ
    rw [aeval_map_algebraMap,aeval_map_algebraMap]
    by_contra! both
    obtain ⟨h,m,l,sq⟩ := common_factor x both.1 both.2
    exact exclude h m l sq
  have nf : f.natDegree = k := ((cleared_degree k).1.natDegree_map _).trans (cleared_degree k).2
  have ng : g.natDegree = k-1 := by
    change (Polynomial.map (algebraMap ℤ ℚ) (cleared k).derivative).natDegree = _
    rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective _ _),
        natDegree_derivative,(cleared_degree k).2]
  have h := resultant_ne_zero _ _ c
  rw [nf,ng] at h
  unfold f g at h
  rw [resultant_map_map] at h
  intro eq
  rw [testNumber,level,Nat.cast_zero,mul_zero,map_zero,sub_zero] at eq
  exact h (by rw [eq,map_zero])

-- A repeated factor would have to survive as a square inside the
-- smaller polynomial, with no root anywhere in the residue field.
theorem inherited {p h : ℕ} (hp : p.Prime) (odd : 2<p) (lt : h < p)
    (failure : testNumber (p+h) 0 = 0) :
    ∃ g : (ZMod p)[X], g.Monic ∧ 2 ≤ g.natDegree ∧
      g^2 ∣ reduce p (cleared h) ∧ ∀ x, g.eval x ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have repeat' : ¬∀ g : ℤ[X], g.Monic → 0 < g.natDegree → ¬g^2 ∣ cleared (p+h) :=
    fun ex => test_of_no_square ex failure
  push Not at repeat'
  obtain ⟨G,mon,pos,dv⟩ := repeat'
  have miss := root_free hp odd (by omega) (by omega) dv
  have m : (reduce p G).Monic := mon.map _
  refine ⟨_,m,?_,small_square hp odd lt dv,miss⟩
  have deg : (reduce p G).natDegree=G.natDegree := mon.natDegree_map _
  by_contra! low
  have lin := m.eq_X_add_C (by omega)
  let g := reduce p G
  apply miss (-(g.coeff 0))
  rw [lin,eval_add,eval_X,eval_C]
  exact neg_add_cancel _

theorem near_prime {p h : ℕ} (hp : p.Prime) (odd : 2<p) (lt : h<p) (gap : h ≤ 3) :
    testNumber (p+h) 0 ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro zero
  obtain ⟨g,_,big,dv,_⟩ := inherited hp odd lt zero
  have bound := natDegree_le_of_dvd dv ((cleared_degree h).1.map _).ne_zero
  rw [natDegree_pow,show (reduce p (cleared h)).natDegree=h from
    ((cleared_degree h).1.natDegree_map _).trans (cleared_degree h).2] at bound
  omega

theorem after_prime {p h : ℕ} (hp : p.Prime) (odd : 2<p) (lt : h<p) (gap : h ≤ 3) :
    ∃ J c, Settled (p+h) J c := settled_of_test (by omega) (near_prime hp odd lt gap)

theorem even_after {p : ℕ} (hp : p.Prime) (odd : 2<p) :
    (∃ J c, Settled (p+1) J c) ∧ (∃ J c, Settled (p+3) J c) := by
  refine ⟨after_prime hp odd (by omega) (by decide),?_⟩
  by_cases eq : p=3
  · subst p
    exact after_prime (p:=5) (h:=1) (by decide) (by decide) (by decide) (by decide)
  · exact after_prime hp odd (by omega) (by decide)

end Window.Settling
