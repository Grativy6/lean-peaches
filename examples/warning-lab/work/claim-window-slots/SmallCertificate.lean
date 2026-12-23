import DifferenceCode
noncomputable section
namespace Window.Slots
open Polynomial Window.FiniteHits

-- Exclude the zero constant. This is the only place in the certificate
-- where primality of the first polynomial is used.
theorem pair_inj {k a b : ℕ} {G H : ℤ[X]} (g : G.natDegree=b+1)
    (prime : Prime G) (apart : ¬ G ∣ H) {u v : Lists a b k}
    (e : pair G H u=pair G H v) : u=v := by
  have eq : (build v.1-build u.1)*G=(build u.2-build v.2)*H := by
    unfold pair at e
    linear_combination -e
  have d := prime.dvd_or_dvd (show G ∣ (build u.2-build v.2)*H from
    by rw [←eq];exact dvd_mul_left _ _)
  have same : build u.2=build v.2 := by
    apply sub_eq_zero.mp
    by_contra ne
    have le := natDegree_le_of_dvd (d.resolve_right apart) ne
    have bound := (natDegree_sub_le _ _).trans (max_le (build_box u.2).deg (build_box v.2).deg)
    omega
  unfold pair at e
  rw [same] at e
  exact Prod.ext (build_inj (mul_right_cancel₀ prime.ne_zero (add_right_cancel e))) (build_inj same)

-- A nonzero constant in the ideal (G,H) with a proved bit bound.
-- No determinant estimate or division of integer coefficients.
theorem constant {k : ℕ} {G H : ℤ[X]} (sg : Small k G) (sh : Small k H)
    (g : 0<G.natDegree) (h : 0<H.natDegree) (gd : G.natDegree≤k) (hd : H.natDegree≤k)
    (prime : Prime G) (apart : ¬ G ∣ H) :
    ∃ (c : ℤ) (A B : ℤ[X]), c≠0 ∧ c.natAbs<2^depth k ∧ A*G+B*H=C c := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero g.ne'
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have al : a<k := by omega
  have bl : b<k := by omega
  obtain ⟨u,v,ne,e⟩ := duplicated G H al bl
  have cert := constant_pair sg sh hb ha al bl e
  let c := (pair G H u - pair G H v).eval 0
  refine ⟨c,build u.1-build v.1,build u.2-build v.2,?_,?_,?_⟩
  · intro zero
    change pair G H u - pair G H v = C c at cert
    rw [zero,map_zero] at cert
    exact ne (pair_inj hb prime apart (sub_eq_zero.mp cert))
  · have small := diff_size sg sh al bl u v 0 0 (by omega) (by omega)
    rw [Nat.cast_zero] at small
    unfold c
    rw [eval_sub,←budget_eq (by omega : 0<k)]
    exact small.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  · rw [show C c=pair G H u - pair G H v from cert.symm,pair,pair]
    ring

theorem obstruct {k : ℕ} {G H : ℤ[X]} (sg : Small k G) (sh : Small k H)
    (g : 0<G.natDegree) (h : 0<H.natDegree) (gd : G.natDegree≤k) (hd : H.natDegree≤k)
    (prime : Prime G) (x : ℤ)
    (dg : (2:ℤ)^depth k ∣ G.eval x) (dh : (2:ℤ)^depth k ∣ H.eval x) : G ∣ H := by
  by_contra apart
  obtain ⟨c,A,B,ne,small,e⟩ := constant sg sh g h gd hd prime apart
  have u := congrArg (eval x) e
  rw [eval_add,eval_mul,eval_mul,eval_C] at u
  have d := dvd_add (dvd_mul_of_dvd_right dg (A.eval x)) (dvd_mul_of_dvd_right dh (B.eval x))
  rw [u] at d
  exact small.not_ge (absolute_floor ne d)

end Window.Slots
