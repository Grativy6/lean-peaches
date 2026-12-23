import TwoAnchors
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

theorem one_odd (hp : p.Prime) (op : p%2=1) (eq : n+1=p^a*h)
    (odd : k%2=1) (lo : p^a≤k) (hi : k<3*p^a) :
    ways n k ≡ h [MOD p] := by
  have one : (p^a)%2=1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr op).pow)
  have set : retained k (p^a)={1} := by
    ext j
    have x : k/p^a<3 := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr hi
    have y : 1≤k/p^a := (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by rwa [one_mul])
    rw [retained,mem_filter,mem_Icc,mem_singleton,Nat.mul_mod,one,one_mul,Nat.mod_mod]
    omega
  have z := inside hp eq k
  rwa [set,base,ite_eq_right (by omega),sum_singleton,Nat.choose_one_right,zero_add] at z

theorem one_even (hp : p.Prime) (op : p%2=1) (eq : n+1=p^a*h)
    (even : k%2=0) (hi : k<2*p^a) :
    ways n k ≡ 1 [MOD p] := by
  have one : (p^a)%2=1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr op).pow)
  have set : retained k (p^a)=∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    have x : k/p^a<2 := (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr hi
    rw [retained,mem_filter,mem_Icc,Nat.mul_mod,one,one_mul,Nat.mod_mod] at hj
    omega
  have z := inside hp eq k
  rwa [set,base,ite_eq_left even,sum_empty,add_zero] at z

theorem two_observers {q u v : ℕ} (e : ways n k=2^b) (odd : k%2=1)
    (hp : p.Prime) (op : p%2=1) (split : n+1=p^a*h) (lo : p^a≤k) (hi : k<3*p^a)
    (hq : q.Prime) (oq : q%2=1) (other : n+1=q^u*v) (low : q^u≤k) (high : k<3*q^u) :
    2^b ≡ h [MOD p] ∧ 2^b ≡ v [MOD q] := by
  rw [←e]
  exact ⟨one_odd hp op split odd lo hi,one_odd hq oq other odd low high⟩

theorem one_period (hp : p.Prime) (op : p%2=1) (eq : n+1=p^a*h)
    (even : k%2=0) (hi : k<2*p^a) (e : ways n k=2^b) :
    orderOf (2 : ZMod p) ∣ b := by
  have z := one_even hp op eq even hi
  rw [e,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at z
  exact orderOf_dvd_iff_pow_eq_one.mpr z

end Window.Inside
