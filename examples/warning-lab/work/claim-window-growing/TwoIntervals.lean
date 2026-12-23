import OddCycle

namespace Window.Growing
open Window.K Window.Warning Window.Warning.Lift Window.Meters

def stepSize (k m d : ℕ) := 2^(k.log2+d)*cycle k m
def charge (k m : ℕ) := k.log2 + Nat.clog 2 ((2*k+1)*cycle k m)
def Room (k m b L d : ℕ) := k*(L+d+charge k m)≤b

variable {k m n d L r s b a x y : ℕ}

theorem high_cap (k : ℕ) : k<2*2^k.log2 := by
  have t := Nat.lt_log2_self (n:=k)
  rwa [pow_succ'] at t

theorem step_positive (hm : Odd m) : 0<stepSize k m d :=
  Nat.mul_pos (Nat.two_pow_pos _) (cycle_positive hm)

theorem power_repeat (e : x ≡ y [MOD 2^(k.log2+d)]) :
    ways x k ≡ ways y k [MOD 2^d] := by
  have first (z : ℕ) : ways (z%2^(k.log2+d)) k ≡ ways z k [MOD 2^d] := by
    have go (i : ℕ) : ways (z%2^(k.log2+d)+2^(k.log2+d)*i) k ≡
        ways (z%2^(k.log2+d)) k [MOD 2^d] := by
      induction i with
      | zero => simp [Nat.ModEq]
      | succ i ih =>
        rw [Nat.mul_succ,←Nat.add_assoc]
        exact (show ways _ k ≡ ways _ k [MOD 2^d] from
          period_upper _ _ _ (high_cap k) _ (Nat.zero_le _)).trans ih
    have a := go (z/2^(k.log2+d))
    rw [Nat.mod_add_div] at a
    exact a.symm
  apply (first x).symm.trans
  rw [show x%2^(k.log2+d)=y%2^(k.log2+d) from e]
  exact first y

theorem both_repeat (hm : Odd m) (eq : x ≡ y [MOD stepSize k m d]) :
    ways x k ≡ ways y k [MOD 2^d*m] := by
  have mod := ((coprime (k:=k) hm).pow_left (k.log2+d))
  obtain ⟨e,h⟩ := (Nat.modEq_and_modEq_iff_modEq_mul mod).mpr eq
  have pc := (Nat.coprime_two_left.mpr hm).pow_left d
  apply (Nat.modEq_and_modEq_iff_modEq_mul pc).mp
  exact ⟨power_repeat e,odd_repeat hm h⟩

theorem both_targets (hk : 0<k) (hm : Odd m) (att : Attainable k m b) (d : ℕ) :
    ∃ r<stepSize k m d, ∀ n, n ≡ r [MOD stepSize k m d] → ways n k ≡ 2^b [MOD 2^d*m] := by
  obtain ⟨x,h⟩ := att
  let p := k.log2
  let y := 0+2^p*inverse p k 0 (2^b) d
  have zero : ways y k ≡ 2^b [MOD 2^d] := by
    have live : response (2^k.log2) 0 k%2=1 := by
      rw [response,ite_eq_left (Nat.log2_self_le hk.ne')]
      cases k-2^k.log2 <;> rfl
    exact reaches _ _ _ _ _ (high_cap k) live
  obtain ⟨z,l,r⟩ := Nat.chineseRemainder ((coprime (k:=k) hm).pow_left (p+d)) y x
  refine ⟨z%stepSize k m d,Nat.mod_lt _ (step_positive hm),?_⟩
  intro n e
  apply (both_repeat hm (e.trans (Nat.mod_modEq _ _))).trans
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_two_left.mpr hm).pow_left d)).mp
  exact ⟨(power_repeat (k:=k) (d:=d) l).trans zero,(odd_repeat hm r).trans h⟩

end Window.Growing
