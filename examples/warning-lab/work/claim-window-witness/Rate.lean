import Universal
namespace Window.Witness

def Pays (k e q : ℕ) := ∃ U, ∀ u≥U, Pass k e u (q*u)

-- Exact rate test. The strict inequality is essential: the finite
-- overhead does not disappear at the boundary.
theorem rate_iff (k e q : ℕ) : Pays k e q ↔ (e+1)*k < 2*e*q := by
  constructor
  · rintro ⟨U,h⟩
    have low := floor_test (h U le_rfl)
    rw [←Nat.mul_assoc _ q U] at low
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt
      (Nat.mul_le_mul_left ((e+1)*k) (by omega : U≤U+3+entry k)) low)
  · intro g
    let c := (e+1)*k*(3+entry k)
    let f := (e+1)*4+2*e*q
    refine ⟨16*f*fixedPart k e+2*c+1,?_⟩
    intro u high
    have p : 0<u := by omega
    have a : lead e u (q*u) ≤ f*u := by
      have h := Nat.mul_le_mul_left (e+1) (by omega : u+3 ≤ 4*u)
      unfold lead f
      nlinarith only [h]
    have b : u≤2*linearPart k e u (q*u) := by
      have v := Nat.mul_le_mul_right u g
      have l : bill k e u = (e+1)*k*u+c := by unfold bill c;ring
      have s : (e+1)*k*u + u ≤ 2*e*(q*u) := by
        have m := Nat.mul_le_mul_right u (show (e+1)*k+1 ≤ 2*e*q from g)
        nlinarith only [m]
      rw [linearPart,l]
      omega
    have lower := Nat.pow_le_pow_left b 2
    have upper := Nat.mul_le_mul_right (fixedPart k e) a
    have small := Nat.mul_lt_mul_of_pos_right
      (by omega : 16*f*fixedPart k e<u) p
    unfold Pass
    nlinarith only [lower,upper,small]

theorem positive_length {k e q u : ℕ} (old : Pass k e u (q*u)) : 0<u := by
  have h := floor_test old
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad,Nat.mul_zero,Nat.mul_zero] at h
  omega

theorem length_mono {k e q u v : ℕ} (old : Pass k e u (q*u)) (le : u≤v) :
    Pass k e v (q*v) := by
  have p := positive_length old
  have a : lead e v (q*v)*u ≤ lead e u (q*u)*v := by
    have h := Nat.mul_le_mul_left (3*(e+1)) le
    unfold lead
    nlinarith only [h]
  have l : bill k e v*u ≤ bill k e u*v := by
    have h := Nat.mul_le_mul_left ((e+1)*k*(3+entry k)) le
    unfold bill
    nlinarith only [h]
  have b : linearPart k e u (q*u)*v ≤ linearPart k e v (q*v)*u := by
    rw [linearPart,linearPart,Nat.sub_mul,Nat.sub_mul,
      show 2*e*(q*u)*v=2*e*(q*v)*u by ring]
    omega
  have aa : lead e v (q*v)*u^2 ≤ lead e u (q*u)*v^2 := by
    rw [sq,sq,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.mul_le_mul a le
  have upper := Nat.mul_le_mul_left (4*fixedPart k e) aa
  have bottom := Nat.pow_le_pow_left b 2
  unfold Pass at *
  have strict := Nat.mul_lt_mul_of_pos_right old (pow_pos (by omega : 0<v) 2)
  have eq : 4*lead e v (q*v)*fixedPart k e*u^2 < linearPart k e v (q*v)^2*u^2 := by
    nlinarith only [strict,upper,bottom]
  exact Nat.lt_of_mul_lt_mul_right eq

theorem length_iff {k e q N : ℕ} (bad : ¬Pass k e N (q*N))
    (good : Pass k e (N+1) (q*(N+1))) (u : ℕ) : Pass k e u (q*u) ↔ N+1≤u := by
  exact ⟨fun yes => lt_of_not_ge fun le => bad (length_mono yes le),length_mono good⟩

end Window.Witness
