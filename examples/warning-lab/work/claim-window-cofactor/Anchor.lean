import PrimePart
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

def cap (k a : ℕ) := Nat.lcmUpto k * (2^a-1)

def Land (k a c : ℕ) : Prop := ways c k=2^a

def Probe (k a p : ℕ) : Prop :=
  ∃ c, c ∣ cap k a ∧ ways c k ≡ 2^a [MOD p]

structure At (n k a p e c : ℕ) : Prop where
  divides : c∣cap k a
  left : ∃ x, x∣part a p e ∧ c*x=n

theorem lcm_pos (k : ℕ) : 0<Nat.lcmUpto k := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  exact fun _ hi => Nat.ne_of_gt (mem_Icc.mp hi).1

theorem rest_pos (ha : 0<a) : 0<(2:ℕ)^a-1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow ha.ne' (by decide))

theorem cap_pos (ha : 0<a) (k : ℕ) : 0<cap k a :=
  Nat.mul_pos (lcm_pos k) (rest_pos ha)

theorem raw (eq : ways n k=2^(a*p^e)) : ∃ c, At n k a p e c := by
  have h := raw_row n k
  rw [eq,←product_eq,←mul_assoc] at h
  obtain ⟨c,x,d,h,w⟩ := Nat.dvd_mul.mp h
  exact ⟨c,d,x,h,w⟩

theorem At.small (atRow : At n k a p e c) (ha : 0<a) : 0<c ∧ c≤cap k a :=
  ⟨Nat.pos_of_dvd_of_pos atRow.divides (cap_pos ha _),
    Nat.le_of_dvd (cap_pos ha _) atRow.divides⟩

theorem At.congr (atRow : At n k a p e c) (hp : p.Prime)
    (safe : ¬p∣2^a-1) : n ≡ c [MOD p] := by
  obtain ⟨x,hx,w⟩ := atRow.left
  rw [←w];simpa only [mul_one] using (same hp safe hx).mul_left c

theorem At.local_test (atRow : At n k a p e c) (hp : p.Prime)
    (safe : ¬p∣2^a-1) (high : k<p) (eq : ways n k=2^(a*p^e)) :
    ways c k ≡ 2^a [MOD p] := by
  have h := (row_digit hp (atRow.congr hp safe) high).symm
  rw [eq] at h
  exact h.trans (remainder hp _ _)

theorem probe (hp : p.Prime) (high : k<p) (eq : ways n k=2^(a*p^e)) :
    Probe k a p := by
  by_cases bad : p∣2^a-1
  · refine ⟨p,bad.trans (dvd_mul_left _ _),?_⟩
    apply (row_digit hp (show p ≡ 0 [MOD p] by simp [Nat.ModEq]) high).trans
    rw [ways]
    exact (Nat.modEq_iff_dvd' (Nat.two_pow_pos a)).mpr bad
  obtain ⟨c,f⟩ := raw eq
  exact ⟨c,f.divides,f.local_test hp bad high eq⟩

theorem any_test (land : Land k a c) (p : ℕ) : Probe k a p := by
  have h := raw_row c k
  rw [land] at h
  exact ⟨c,h,by rw [land]⟩

theorem unique (pos : 0<k) (u : Land k a c) (v : Land k a d) : c=d := by
  rcases lt_trichotomy c d with lt|yes|gt
  · exact ((Lift.strict_runs k d c pos lt).ne (u.trans v.symm)).elim
  · exact yes
  exact ((Lift.strict_runs k c d pos gt).ne (v.trans u.symm)).elim

end Window.Cofactor
