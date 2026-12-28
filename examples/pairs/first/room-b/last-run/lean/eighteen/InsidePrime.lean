import BothParities
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

theorem digits (hp : p.Prime) (same : N ≡ y [MOD p^a]) (limit : i<p^a) :
    N.choose i ≡ y.choose i [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  induction a generalizing N y i with
  | zero =>
    rw [pow_zero] at limit
    rw [show i=0 by omega,Nat.choose_zero_right,Nat.choose_zero_right]
  | succ a ih =>
    rw [pow_succ'] at same limit
    have bottom : N%p=y%p := same.of_dvd (dvd_mul_right _ _)
    have top : N/p ≡ y/p [MOD p^a] := by
      unfold Nat.ModEq
      rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self y,
        show N % (p*p^a) = y % (p*p^a) from same]
    apply Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
    apply Nat.ModEq.trans _ Choose.choose_modEq_choose_mod_mul_choose_div_nat.symm
    rw [bottom]
    exact (Nat.ModEq.refl _).mul (ih top ((Nat.div_lt_iff_lt_mul hp.pos).mpr
      (by rwa [mul_comm])))

theorem read_count (hp : p.Prime) (same : N ≡ y [MOD p^a]) (limit : k<p^a) :
    count N k ≡ count y k [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff,count,count,Nat.cast_sum,Nat.cast_sum]
  exact sum_congr rfl fun _ hj => (ZMod.natCast_eq_natCast_iff ..).mpr
    (digits hp same ((seat.mp hj).2.1.trans_lt limit))

theorem erased (hp : p.Prime) (dv : p^a∣N) (skip : ¬p^a∣j) :
    p ∣ N.choose j := by
  by_contra h
  apply skip
  apply ((hp.coprime_iff_not_dvd.mpr h).pow_left a).dvd_of_dvd_mul_right
  rcases j with _|j
  · rw [zero_mul];exact dvd_zero _
  rcases N with _|N
  · simp [Nat.choose_zero_succ] at h
  rw [mul_comm,←Nat.add_one_mul_choose_eq]
  exact dv.trans (dvd_mul_right _ _)

/-- Retain only positive indices. The constant term is recorded separately. -/
def retained (k q : ℕ) := (Icc 1 (k/q)).filter fun j => (q*j)%2=k%2

theorem divide (hp : p.Prime) (k a h : ℕ) :
    count (p^a*h) k ≡ ∑ j ∈ retained k (p^a), h.choose j [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let q := p^a
  have pq : 0<q := pow_pos hp.pos _
  let s := (seats k).filter (fun j => q∣j)
  rw [←ZMod.natCast_eq_natCast_iff,count,Nat.cast_sum,Nat.cast_sum]
  have drop : (∑ j ∈ s, ((p^a*h).choose j : ZMod p)) =
      ∑ j ∈ seats k, ((p^a*h).choose j : ZMod p) := by
    apply sum_subset (filter_subset ..)
    intro j hj gone
    have missing : ¬ q∣j := fun dv => gone (mem_filter.mpr ⟨hj,dv⟩)
    simpa using (ZMod.natCast_eq_natCast_iff _ 0 p).mpr
      (Nat.modEq_zero_iff_dvd.mpr (erased hp (dvd_mul_right q h) missing))
  rw [←drop,eq_comm]
  apply sum_bij (fun j _ => q*j)
  · intro j hj
    obtain ⟨⟨pos,le⟩,e⟩ := mem_filter.mp hj |>.imp_left mem_Icc.mp
    refine mem_filter.mpr ⟨seat.mpr ⟨Nat.mul_pos pq pos,?_,e⟩,dvd_mul_right q j⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le pq).mp le
  · intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left pq e
  · intro j hj
    obtain ⟨g,t,rfl⟩ := mem_filter.mp hj
    obtain ⟨pos,le,e⟩ := seat.mp g
    refine ⟨t,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le pq).mpr
      (by rwa [mul_comm])⟩, e⟩,rfl⟩
    by_contra! ht
    rw [show t=0 by omega,mul_zero] at pos;omega
  intro j _
  exact (ZMod.natCast_eq_natCast_iff ..).mpr
    (Choose.choose_pow_mul_pow_mul_modEq_choose_nat (k:=a) (p:=p)).symm

theorem inside (hp : p.Prime) (split : n+1=p^a*h) (k : ℕ) :
    ways n k ≡ base k + ∑ j ∈ retained k (p^a), h.choose j [MOD p] := by
  rw [paired,split]
  exact (divide hp ..).add_left _

end Window.Inside
