import MissingPair
import Exceptional

noncomputable section
namespace Window.Roots
open Window.Settling Window.Warning Window.Slots Polynomial Finset

-- From one sufficiently late hit we obtain a uniform depth at which
-- the existing branch computation must succeed.
def deadline (k : ℕ) := 2*(k.log2+depth k)

theorem forced_success {k n : ℕ} (hk : 2≤k) (hit : Extra n k)
    (late : threshold k≤n.log2) : ∃ c, Window.Census.forest k (deadline k) 0=some c := by
  have p := forced_prime (by omega) hit late
  obtain ⟨u,A,B,ne,small,e⟩ := derivative_cert hk p
  apply finite_at (by omega : 0<k)
  rintro x ⟨a,b⟩
  rw [Nat.cast_zero,mul_zero,sub_zero] at a
  have h := congrArg (eval (x:ℤ)) e
  rw [eval_add,eval_mul,eval_mul,eval_C] at h
  have d := dvd_add (dvd_mul_of_dvd_right a (A.eval x)) (dvd_mul_of_dvd_right b (B.eval x))
  exact small.not_ge (Window.FiniteHits.absolute_floor ne (d.trans (dvd_of_eq h)))

theorem zero_simple {k B c : ℕ} (hk : 0<k) (ok : Window.Census.forest k B 0=some c) :
    Simple (binaryPolynomial k) := by
  intro z hz e
  have rep : Reports 0 (fun _ => 0) := fun b => by rw [map_zero,Nat.cast_zero]
  have bad : Exceptional k 0 := ⟨z,by rw [mul_zero];exact hz,e⟩
  apply (exceptional_iff hk rep).mp bad
  refine ⟨B+1,c,by omega,?_⟩
  intro b le x agree
  exact Window.Census.whole ok _ _ (by omega) (agree.of_dvd (Nat.pow_dvd_pow _ (Nat.le_succ B)))

theorem simple_iff_passed {k : ℕ} (hk : 0<k) :
    Simple (binaryPolynomial k) ↔ ∃ B c, Window.Census.forest k B 0 = some c := by
  constructor
  · intro h
    have rep : Reports 0 (fun _ => 0) := fun b => by rw [map_zero,Nat.cast_zero]
    have good : Fixed k (fun _ => 0) := by
      by_contra no
      obtain ⟨x,xh,dx⟩ := (exceptional_iff hk rep).mpr no
      rw [mul_zero] at xh
      exact h x xh dx
    obtain ⟨B,c,_,ok⟩ := (passed_iff_fixed hk rep.compatible).mpr good
    exact ⟨B,c,ok⟩
  · exact fun ⟨_,_,ok⟩ => zero_simple hk ok

def square (k : ℕ) := IsSquare ((cleared k).discr : D)

def Pattern (k r : ℕ) :=
  (r=k ∧ square k) ∨ (r+2=k ∧ ¬ square k) ∨ r+3≤k

theorem pattern {k : ℕ} (hk : 0<k) (simple : Simple (binaryPolynomial k)) :
    Pattern k (places k).card := by
  have h := defect (binary_monic k) simple
  have c : (binaryPolynomial k).discr = ((cleared k).discr : D) :=
    map_discr (cleared_degree _).1 (by rw [(cleared_degree _).2];exact hk)
  rw [binary_degree,c] at h
  exact h

end Window.Roots
