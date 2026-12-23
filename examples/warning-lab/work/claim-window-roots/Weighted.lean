import Taper
noncomputable section
namespace Window.Roots
open Polynomial Window.Settling Window.FiniteHits

structure Envelope (P : ℤ[X]) (d R H : ℕ) : Prop where
  degree : P.natDegree ≤ d
  term : ∀ i≤d, (P.coeff i).natAbs ≤ H*R^(d-i)

theorem Envelope.reduce {P : ℤ[X]} {d R H k : ℕ} (p : Envelope P (d+1) R H)
    (le : k≤d+1) (f : Envelope (cleared k) k R 1) :
    ∃ Q : ℤ[X], Envelope Q d R (H*(2*R)) ∧ cleared k ∣ P-Q := by
  let F := cleared k
  let j := d+1-k
  let b := P.coeff (d+1)
  let W := C b * (F * X^j)
  have mon : F.Monic := (cleared_degree k).1
  have e : F.natDegree=k := (cleared_degree k).2
  have l : W.natDegree ≤ d+1 := by
    apply (natDegree_C_mul_le _ _).trans
    exact natDegree_mul_le.trans (by rw [natDegree_X_pow,e];unfold j;omega)
  have zero : (P-W).coeff (d+1)=0 := by
    rw [coeff_sub,show W=C b * (F*X^j) by rfl,coeff_C_mul,coeff_mul_X_pow',
      ite_eq_left (by unfold j;omega : j ≤ d+1),show d+1-j=F.natDegree by unfold j;omega,
      coeff_natDegree,mon.leadingCoeff,mul_one]
    exact sub_self _
  have small : (P-W).natDegree≤d := by
    have ub := (natDegree_sub_le _ _).trans (max_le p.degree l)
    by_contra! bad
    have eq : (P-W).natDegree=d+1 := by omega
    have no : P-W≠0 := by intro z;rw [z,natDegree_zero] at eq;omega
    apply leadingCoeff_ne_zero.mpr no
    rwa [leadingCoeff,eq]
  refine ⟨P-W,⟨small,?_⟩,?_⟩
  · intro i hi
    have rate : b.natAbs ≤ H := by simpa [b] using p.term (d+1) le_rfl
    have cost : (W.coeff i).natAbs ≤ H*R^(d+1-i) := by
      rw [show W=C b * (F*X^j) by rfl,coeff_C_mul,Int.natAbs_mul,coeff_mul_X_pow']
      apply Nat.mul_le_mul rate
      split
      · rename_i done
        have q := f.term (i-j) (by unfold j;omega)
        rw [one_mul,show k-(i-j)=d+1-i by unfold j at *;omega] at q
        exact q
      · exact Nat.zero_le _
    rw [coeff_sub]
    apply (Int.natAbs_sub_le _ _).trans
    apply (Nat.add_le_add (p.term i (by omega)) cost).trans
    rw [show d+1-i=d-i+1 by omega,pow_succ]
    exact le_of_eq (by ring)
  · rw [sub_sub_cancel]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem Envelope.finish {P : ℤ[X]} {d R H k : ℕ} (p : Envelope P d R H)
    (pos : 0<R) (f : Envelope (cleared k) k R 1) :
    ∃ Q, Reduced (cleared k) P Q (H*(2*R)^d) := by
  by_cases le : k≤d ∧ 0<d
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero le.2.ne'
    obtain ⟨Q,q,one⟩ := p.reduce le.1 f
    obtain ⟨M,m,two⟩ := q.finish pos f
    refine ⟨M,?_,by simpa only [sub_add_sub_cancel] using dvd_add one two⟩
    rw [pow_succ',←mul_assoc]
    exact m
  · refine ⟨P,⟨by rw [(cleared_degree k).2];have := p.degree;omega,?_⟩,by simp⟩
    intro i
    by_cases low : i≤d
    · exact (p.term i low).trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right pos (Nat.sub_le d i)).trans (Nat.pow_le_pow_left (by omega) _)))
    · simp [coeff_eq_zero_of_natDegree_lt (p.degree.trans_lt (by omega : d < i))]
termination_by d

theorem cheap_reduction {P : ℤ[X]} {d H k : ℕ} (b : Box P d H) :
    ∃ Q, Reduced (cleared k) P Q (H*(2^(perStep k+1))^d) := by
  let R := 2^perStep k
  have pos : 0<R := Nat.two_pow_pos _
  have p : Envelope P d R H :=
    ⟨b.deg,fun i _ => (b.bound _).trans (Nat.le_mul_of_pos_right _ (pow_pos pos _))⟩
  have f : Envelope (cleared k) k R 1 :=
    ⟨(cleared_degree _).2.le,fun i le => by rw [one_mul];exact small_entry k i le⟩
  rw [pow_succ']
  exact p.finish pos f

end Window.Roots
