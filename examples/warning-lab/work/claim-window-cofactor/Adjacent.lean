import Descent
import TenReadings
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

/-- The two factors seen after removing the part that returns to 1 modulo p. -/
structure Pair (n k a p e c d : ℕ) : Prop where
  low : At n k a p e c
  divides : d ∣ fee k * (2^a-1)
  high : ∃ y, y∣part a p e ∧ d*y=n+1

theorem pair_of (eq : ways n (2*m)=2^(a*p^e)) : ∃ c d, Pair n (2*m) a p e c d := by
  obtain ⟨c,g⟩ := raw eq
  have h := (neighbors eq).2
  rw [←product_eq,←mul_assoc] at h
  obtain ⟨d,x,dv,v,w⟩ := Nat.dvd_mul.mp h
  exact ⟨c,d,g,dv,x,v,w⟩

theorem Pair.left (s : Pair n k a p e c d) : c∣n := by
  obtain ⟨y,_,h⟩ := s.low.left
  exact ⟨y,h.symm⟩

theorem Pair.right (s : Pair n k a p e c d) : d∣n+1 := by
  obtain ⟨y,_,h⟩ := s.high
  exact ⟨y,h.symm⟩

theorem Pair.coprime (s : Pair n k a p e c d) : c.Coprime d :=
  Nat.Coprime.of_dvd s.left s.right (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))

theorem Pair.both (s : Pair n k a p e c d) : c*d ∣ cap k a := by
  have small : fee k ∣ Nat.lcmUpto k := by
    apply Finset.lcm_dvd
    intro i h
    apply Finset.dvd_lcm (f:=id) (s:=Icc 1 k) (b:=i)
    exact (mem_filter.mp h).1
  exact s.coprime.mul_dvd_of_dvd_of_dvd s.low.divides
    (s.divides.trans (Nat.mul_dvd_mul small (dvd_refl _)))

theorem Pair.offset (s : Pair n k a p e c d) (hp : p.Prime)
    (safe : ¬p∣2^a-1) : n+1 ≡ d [MOD p] := by
  obtain ⟨v,hv,eq⟩ := s.high
  rw [←eq]
  simpa only [mul_one] using (same hp safe hv).mul_left d

theorem Pair.credit (s : Pair n k a p e c d) (hp : p.Prime)
    (safe : ¬p∣2^a-1) :
    c+1 ≡ d [MOD p] :=
  ((s.low.congr hp safe).symm.add_right 1).trans (s.offset hp safe)

theorem Pair.equal (s : Pair n k a p e c d) (hp : p.Prime)
    (ha : 0<a) (large : cap k a+1<p) : d=c+1 := by
  have small : 2^a-1<p := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (lcm_pos k))
    (lt_trans (Nat.lt_succ_self _) large)
  have safe : ¬p∣2^a-1 := fun h => small.not_ge (Nat.le_of_dvd (rest_pos ha) h)
  have cpos := s.low.small ha
  have far := Nat.le_of_dvd (cap_pos ha _) s.both
  exact (s.credit hp safe).symm.eq_of_lt_of_lt
    ((Nat.le_mul_of_pos_left d cpos.1).trans_lt (by omega)) (by omega)

theorem Pair.small (s : Pair n k a p e c d) (hp : p.Prime)
    (ha : 0<a) (large : cap k a+1<p) :
    c*(c+1) ≤ cap k a := by
  have t := Nat.le_of_dvd (cap_pos ha _) s.both
  rwa [s.equal hp ha large] at t

def edge (k a : ℕ) := (cap k a).sqrt

theorem Pair.bound (s : Pair n k a p e c d) (hp : p.Prime)
    (ha : 0<a) (large : cap k a+1<p) :
    c≤Window.Cofactor.edge k a := by
  apply Nat.le_sqrt.mpr
  exact (Nat.mul_le_mul_left _ (Nat.le_succ c)).trans (s.small hp ha large)

theorem Pair.past (s : Pair n k a p e c d) (hp : p.Prime) (hk : k<p)
    (ha : 0<a) (large : cap k a+1<p) (cover : ways (edge k a) k<p)
    (eq : ways n k=2^(a*p^e)) : Land k a c := by
  have limit : 2^a-1 ≤ cap k a := Nat.le_mul_of_pos_left _ (lcm_pos k)
  have safe : ¬p∣2^a-1 := fun v => (show p>2^a-1 by omega).not_ge
    (Nat.le_of_dvd (rest_pos ha) v)
  exact (s.low.local_test hp safe hk eq).eq_of_lt_of_lt
    ((ways_mono_runs _ _ _ (s.bound hp ha large)).trans_lt cover)
    (by have := Nat.two_pow_pos a;omega)

end Window.Cofactor
