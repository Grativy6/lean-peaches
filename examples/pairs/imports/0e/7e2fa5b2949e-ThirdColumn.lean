import LastStep
namespace ThirdColumn
open LastStep Window.K Window.Warning Window.Periods

def bill3 (d : ℕ) := d*(d*d+23)
def test (m : ℕ) := ∃ d < 6*m, ¬m∣d ∧ 6*m ∣ bill3 d

theorem previous_bill (m n d : ℕ) (a : Agree m 2 d n) (b : Agree m 3 d n) :
    6*m ∣ bill3 d := by
  obtain ⟨u,U⟩ := Nat.modEq_iff_dvd.mp (Nat.ModEq.symm a)
  obtain ⟨v,V⟩ := Nat.modEq_iff_dvd.mp (Nat.ModEq.symm b)
  have f := (combine n d).2
  rw [←Nat.cast_add,←count2,←count2,←count3,←count3,←mul_sub,←mul_sub] at f
  rw [←Int.natCast_dvd_natCast,bill3];push_cast
  refine ⟨4*v-(2*n+d-1)*u,?_⟩
  linear_combination -f + 24*V - 6*(2*(n:ℤ)+d-1)*U

theorem bounded (m d : ℕ) (p : 0<m) (h : ¬m∣d) (e : 6*m ∣ bill3 d) : test m := by
  have r : d%(6*m) ≡ d [MOD 6*m] := Nat.mod_mod _ _
  have f : bill3 (d%(6*m)) ≡ bill3 d [MOD 6*m] := r.mul ((r.mul r).add_right 23)
  exact ⟨d%(6*m),Nat.mod_lt _ (by omega),
    fun j => h ((r.dvd_iff (dvd_mul_left m 6)).mp j),(f.dvd_iff (dvd_refl _)).mpr e⟩

theorem odd_eight (d : ℕ) (l : d%2=1) : 8 ∣ bill3 d := by
  unfold bill3
  apply dvd_mul_of_dvd_right
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod]
  have h : d%8=1 ∨ d%8=3 ∨ d%8=5 ∨ d%8=7 := by omega
  rcases h with a|a|a|a <;> rw [a]

-- An odd quotient forces h to be divisible by four. One shift
-- by h then supplies the additional factor of two.
theorem raise (m h d : ℕ) (H : m∣h) (A : ¬ m ∣ d) (O : d%2=1)
    (B : 2*h ∣ bill3 d) :
    ∃ z, ¬m ∣ z ∧ z%2=1 ∧ 4*h ∣ bill3 z := by
  obtain ⟨q,Q⟩ := B
  rcases Nat.mod_two_eq_zero_or_one q with even|odd
  · refine ⟨d,A,O,q/2,?_⟩
    calc
      _ = 2*h*(2*(q/2)) := by rw [show 2*(q/2)=q by omega,Q]
      _ = _ := by ring
  have f : 4 ∣ h*q := by
    have e := odd_eight d O
    rw [Q, mul_assoc] at e
    omega
  have h4 := (show Nat.Coprime 4 q from
    (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣q by omega)).pow_left 2).dvd_of_dvd_mul_right f
  refine ⟨d+h,fun t => A ((Nat.dvd_add_left H).mp t),by omega,
    q/2+1+(3*(d/2)*(d/2)+3*(d/2)+6+3*d*(h/4)+4*(h/4)*(h/4)),?_⟩
  calc
    bill3 (d+h) = bill3 d+h*(3*d*d+3*d*h+h*h+23) := by unfold bill3;ring
    _ = _ := by
      rw [Q]
      generalize ex : d/2=x
      generalize ey : h/4=y
      generalize ez : q/2=z
      rw [show q=2*z+1 by omega,show d=2*x+1 by omega,show h=4*y by omega]
      ring

theorem convenient (m d : ℕ) (a : ¬ m ∣ d) (c : 6*m ∣ bill3 d) :
    ∃ z, ¬m∣z ∧ 6*m ∣ bill3 z ∧ 24*m ∣ bill3 z*(3*z*z+64) := by
  rcases Nat.mod_two_eq_zero_or_one d with even|odd
  · obtain ⟨r,rfl⟩ := Nat.dvd_of_mod_eq_zero even
    obtain ⟨q,Q⟩ := c
    refine ⟨2*r,a,⟨q,Q⟩,q*(3*r*r+16),?_⟩
    rw [Q]
    ring
  · rw [show 6*m=2*(3*m) by ring] at c
    obtain ⟨x,X,o,Y⟩ := raise m (3*m) d (dvd_mul_left _ _) a odd c
    rw [show 4*(3*m)=2*(6*m) by ring] at Y
    obtain ⟨z,Z,_,q,Q⟩ := raise m (6*m) x (dvd_mul_left _ _) X o Y
    exact ⟨z,Z,⟨4*q,by rw [Q];ring⟩,⟨q*(3*z*z+64),by rw [Q];ring⟩⟩

def start (d : ℕ) := d.choose 2+11

theorem start_value (d : ℕ) : 2*(start d:ℤ) + d + 1 = (d:ℤ)*d+23 := by
  have e : 2*(d.choose 2 : ℤ) = (d:ℤ)*(d-1) := by
    by_cases z : d=0
    · subst d;decide
    have q := congrArg (fun v : ℕ => (v:ℤ)) (marked (Nat.pos_of_ne_zero z) (by decide : 0 < 2))
    rw [show 2-1=1 by decide,Nat.choose_one_right] at q
    push_cast [Nat.one_le_of_lt (Nat.pos_of_ne_zero z)] at q
    linear_combination -q
  unfold start
  push_cast
  linear_combination e

theorem first_values (d : ℕ) :
    2*((ways (start d+d) 2:ℤ)-ways (start d) 2) = bill3 d ∧
    24*((ways (start d+d) 3:ℤ)-ways (start d) 3) = (bill3 d:ℤ)*(3*d*d+64) := by
  have N := start_value d
  have h : P2 ((start d:ℤ)+d)-P2 (start d) = bill3 d := by
    unfold P2 bill3
    push_cast
    linear_combination (d:ℤ)*N
  constructor
  · rw [mul_sub,count2,count2,Nat.cast_add,h]
  · have f := (combine (start d) d).2
    rw [h] at f
    rw [←Nat.cast_add,←count3,←count3] at f
    unfold bill3 at f ⊢
    push_cast at *
    linear_combination f + 3*d*((d:ℤ)*d+23)*N

theorem iff_three (m : ℕ) (M : 0<m) : sharp m 3 ↔ test m := by
  constructor
  · rintro ⟨n,d,H,T⟩
    exact bounded _ _ M (fun u => T ((last_test (by decide) H).mpr u))
      (previous_bill m n d (columns H 2 le_rfl (by decide)) (columns H 3 (by decide) le_rfl))
  · rintro ⟨t,_,a,b⟩
    obtain ⟨d,N,⟨q,Q⟩,⟨z,Z⟩⟩ := convenient _ _ a b
    obtain ⟨x,y⟩ := first_values d
    have A : Agree m 2 d (start d) := by
      apply Nat.ModEq.symm
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨3*q,?_⟩
      apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
      rw [x,Q]
      push_cast
      ring
    have B : Agree m 3 d (start d) := by
      apply Nat.ModEq.symm
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨z,?_⟩
      apply mul_left_cancel₀ (by decide : (24:ℤ) ≠ 0)
      rw [y]
      have f := congrArg (fun u : ℕ => (u:ℤ)) Z
      push_cast at f
      rw [f];ring
    have W : Run m 3 d (start d) (3-1) := by
      intro i I
      interval_cases i
      · exact B
      · exact (down B).mpr A
    exact ⟨start d,d,W,fun h => N ((last_test (by decide) W).mp h)⟩

end ThirdColumn
