import DeepExamples

/- Extending #113. Only sample positions 128 through 137 are added.
   A position not congruent to 10 mod 128 costs fewer than seven
   powers of two, even on a disk much deeper than that. -/
noncomputable section
namespace Stripes.Deep
open Polynomial Window.Settling Density Frequency Stripes.Continue Center Moments

variable {x a n p d m N k y h q i j : ℕ}

/-- Keep a lower bound on the base content together with the exact
    layer of the short sum. The next ten factors are uniformly cheap. -/
def Through (k x D i j : ℕ) :=
  ∃ v c, Layer (onDisk x D (segment k i)) v j ∧
    C ((2:ℤ)^c) ∣ onDisk x D (Stripes.base i) ∧ v+7 ≤ c+i ∧ v+D ≤ c+137

theorem carry {D : ℕ} (rem : x%128=10) (lo : 137 < x) (bound : x<2^D)
    (fromI : 127 ≤ i) (toI : i < 137) (old : Through k x D i j) :
    Through k x D (i+1) j := by
  obtain ⟨v,c,P,B,U,V⟩ := old
  obtain ⟨t,L,_⟩ := linear_cost x D (i+1)
  have cheap : t<7 := by
    by_contra! big
    have dv := (C_dvd_iff_dvd_coeff _ _).mp L.divides 0
    rw [pole_term,coeff_add,coeff_C_mul,coeff_X_zero,mul_zero,add_zero,coeff_C_zero] at dv
    have e : i+1 ≡ x [MOD 128] := by
      rw [Nat.modEq_iff_dvd]
      exact dvd_trans (pow_dvd_pow (2:ℤ) big) dv
    unfold Nat.ModEq at e
    omega
  have L0 : Layer (onDisk x D (pole (i+1))) t 0 := by
    rw [in_word bound,Nat.mod_eq_of_lt (by omega : i+1<2^D),ite_eq_right (by omega : i+1≠x)] at L
    exact L
  have high : C ((2:ℤ)^(t+v+1)) ∣ C (w k (i+1))*onDisk x D (Stripes.base i) := by
    apply dvd_trans _ (mul_dvd_mul (weight_dvd k (i+1)) B)
    rw [←C_mul,←pow_add]
    exact map_dvd C (pow_dvd_pow _ (by omega))
  have T := (L0.mul P).add_high high
  rw [← disk_mul,show C (w k (i+1)) = onDisk x D (C (w k (i+1))) by simp [onDisk],
    ← disk_mul,← disk_add,← segment_next,zero_add] at T
  refine ⟨t+v,t+c,T,?_,by omega,by omega⟩
  rw [base_next,disk_mul,pow_add,C_mul]
  exact mul_dvd_mul L0.divides B

theorem extra_ten {D : ℕ} (rem : x%128=10) (lo : 137<x) (bound : x<2^D)
    (low : 127≤k) (start : Through k x D 127 j) :
    size k x D=samples k x D+j := by
  have walk (i : ℕ) (p : 127 ≤ i) (u : i≤137) : Through k x D i j := by
    induction i,p using Nat.le_induction with
    | base => exact start
    | succ z z0 ih => exact carry rem lo bound z0 (by omega) (ih (by omega))
  obtain ⟨v,c,P,B,_,cost⟩ := walk (min k 137) (by omega) (by omega)
  have e : samples (min k 137) x D=0 := by rw [samples,ite_eq_right (by omega)]
  by_cases small : k ≤ 137
  · rw [min_eq_left small] at P e
    rw [size_eq,e,P.degree,zero_add]
  rw [min_eq_right (by omega : 137 ≤ k)] at P B e
  have A : Ready k x D 137 := ⟨v,c,by rw [P.degree];exact P,B,cost⟩
  simpa only [P.degree,e,add_zero] using same_symbol bound A (by omega)

structure Wider (a d p m N : ℕ) : Prop where
  cover : tri (d+1) ≤ N
  short : N < 2^d
  budget : baseOrder d p+3*m ≤ N ∨ a=10 ∧ d=7 ∧ p=3 ∧ N=127 ∧ m≤42

theorem Wider.earlier (r : Wider a d p m N) (le : i ≤ m) : Wider a d p i N :=
  ⟨r.cover,r.short,by have := r.budget;omega⟩

theorem wide_index (t : Transfer k a n p d) (r : Wider a d p m N)
    (odd : Odd y) (lt : y<2^m) :
    degree2 (onDisk y m (poly k a d N))+1=indexAt k a d m y := by
  rcases r.budget with good|⟨rfl,rfl,rfl,rfl,le⟩
  · exact short_index t ⟨r.cover,r.short,good⟩ odd lt
  have lo := address t.seed.1 lt
  have far : 137 < addr 10 7 y := by
    obtain ⟨j,e⟩ := odd
    unfold addr
    omega
  have full := symbol_eq (k:=k) lo
  unfold poly indexAt
  rw [Lift.compose_disk,←addr]
  by_cases small : k≤127
  · rw [min_eq_left small,←size_eq]
    rw [samples,ite_eq_right (by omega)] at full
    omega
  obtain ⟨leA,s,unit,P⟩ := t.parent r.cover r.short
  obtain ⟨v,j,Q,H,_⟩ := Frequency.content_bound P m lt
  rw [Lift.compose_disk,←addr] at Q
  have base : C ((2:ℤ)^(7+s)) ∣ onDisk 10 7 (Stripes.base (min k 127)) := by
    rw [rest_eq leA]
    obtain ⟨U,hU⟩ := unit.divides
    rw [hU,pow_add,C_mul]
    exact ⟨X*U,by ring⟩
  have div := Lift.under_dvd base y m
  rw [Lift.compose_disk,←addr,min_eq_right (by omega : 127 ≤ k)] at div
  rw [min_eq_right (by omega : 127 ≤ k)] at Q ⊢
  unfold baseOrder at H
  have start : Through k (addr 10 7 y) (7+m) 127 j :=
    ⟨v,7+s,Q,div,by omega,by omega⟩
  have last := extra_ten (by unfold addr;omega) far lo (by omega) start
  rw [Q.degree]
  omega

end Stripes.Deep
