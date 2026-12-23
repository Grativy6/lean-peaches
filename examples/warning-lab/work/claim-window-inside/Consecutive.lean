import OneResidue
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

structure Split (n k b c d : ℕ) : Prop where
  left : c ∣ Nat.lcmUpto k
  right : d ∣ fee k
  low : ∃ x, x∣2^b-1 ∧ c*x=n
  high : ∃ y, y∣2^b-1 ∧ d*y=n+1

theorem pieces (eq : ways n (2*m)=2^b) :
    ∃ c d, Split n (2*m) b c d := by
  obtain ⟨left,right⟩ := neighbors eq
  obtain ⟨c,x,cl,xl,e⟩ := Nat.dvd_mul.mp left
  obtain ⟨d,y,dl,yl,f⟩ := Nat.dvd_mul.mp right
  exact ⟨c,d,cl,dl,⟨x,xl,e⟩,⟨y,yl,f⟩⟩

theorem small_anchor (hp : Stem p b) (mult : ∃ x, x∣2^b-1 ∧ c*x=n) :
    n ≡ c [MOD p] := by
  obtain ⟨x,dv,rfl⟩ := mult
  simpa only [mul_one] using (divisor_returns hp dv).mul_left c

theorem Split.adjacent (s : Split n k b c d)
    (hp : Stem p b) (big : Nat.lcmUpto k+1 < p) (wide : fee k < p) : d=c+1 := by
  have e : d ≡ c+1 [MOD p] := (small_anchor hp s.high).symm.trans
    ((small_anchor hp s.low).add_right 1)
  have nz : Nat.lcmUpto k≠0 := Finset.lcm_ne_zero_iff.mpr (by
    intro i hi
    exact Nat.ne_of_gt (mem_Icc.mp hi).1)
  have csmall : c+1<p := by have := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) s.left;omega
  have dsmall := (Nat.le_of_dvd (fee_pos k) s.right).trans_lt wide
  unfold Nat.ModEq at e
  rwa [Nat.mod_eq_of_lt dsmall,Nat.mod_eq_of_lt csmall] at e

theorem Split.echo (s : Split n k b c d) (hp : Stem p b) (big : k<p)
    (eq : ways n k=2^b) : ways c k ≡ 2 [MOD p] := by
  have h := (row_digit hp.1 (small_anchor hp s.low) big).symm
  rw [eq] at h
  exact h.trans hp.starts

/-- The small value c=1 is a genuine exception, with ways 1 k = 2 for k>0. -/
theorem reduction (hp : Stem p b) (big : Nat.lcmUpto (2*m)+1<p)
    (wide : fee (2*m)<p) (far : 2*m<p) (eq : ways n (2*m)=2^b) :
    ∃ c, Split n (2*m) b c (c+1) ∧ ways c (2*m) ≡ 2 [MOD p] := by
  obtain ⟨c,d,s⟩ := pieces eq
  rw [s.adjacent hp big wide] at s
  exact ⟨c,s,s.echo hp far eq⟩

theorem short_or_one (hp : Stem p b) (big : Nat.lcmUpto (2*m)+1<p)
    (wide : fee (2*m)<p) (far : 2*m<p) (eq : ways n (2*m)=2^b)
    (too : ways (fee (2*m)) (2*m)<p) (pm : 0<m) :
    Split n (2*m) b 1 2 := by
  obtain ⟨c,s,e⟩ := reduction hp big wide far eq
  have low : c+1≤fee (2*m) := Nat.le_of_dvd (fee_pos _) s.right
  have cap := (ways_mono_runs _ _ _ (by omega : c≤fee (2*m))).trans_lt too
  unfold Nat.ModEq at e
  rw [Nat.mod_eq_of_lt cap, Nat.mod_eq_of_lt (by omega : 2<p)] at e
  have ne : c=1 := by
    by_contra bad
    have pos : 0<c := Nat.pos_of_dvd_of_pos s.left (by
      apply Nat.pos_of_ne_zero; apply Finset.lcm_ne_zero_iff.mpr
      intro i hi;exact Nat.ne_of_gt (mem_Icc.mp hi).1)
    have bound := ways_mono_runs (2*m) 2 _ (by omega : 2≤c)
    rw [saturated _ _ (by omega),e] at bound
    omega
  subst c;exact s

end Window.Inside
