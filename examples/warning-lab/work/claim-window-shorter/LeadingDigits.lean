import SmallSteps

namespace Window.Meters
open Window.K Window.Warning

-- L places after the leading one. The visible exponent is the real
-- leading index of the count, so it cannot be adjusted to fit a test.
def Echo (k M L n b : ℕ) : Prop :=
  k<n ∧ L≤b ∧ 2^b<ways n k ∧ (ways n k).log2=b ∧
    ways n k / 2^(b-L) = 2^L ∧ ways n k ≡ 2^b [MOD M] ∧ ¬Extra n k

variable {k n M L b : ℕ}

theorem high_digits (lo : L≤b) (above : 2^b<n) (close : 2^L*(n-2^b)<2^b) :
    n.log2=b ∧ n/2^(b-L)=2^L := by
  have e : 2^L*2^(b-L)=2^b := by rw [←pow_add,Nat.add_sub_of_le lo]
  have near : n-2^b<2^(b-L) :=
    Nat.lt_of_mul_lt_mul_left (close.trans_eq e.symm)
  have separation : n<2^(b+1) := by
    have t := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le b L)
    rw [pow_succ]
    omega
  exact ⟨(Nat.log2_eq_iff (by omega : n≠0)).mpr ⟨above.le,separation⟩,
    Nat.div_eq_of_lt_le (e.trans_le above.le) (by rw [Nat.add_mul,one_mul,e];omega)⟩

theorem all_large_multiples (hk : 0<k) (hm : 0<M) :
    ∃ t, 0<t ∧ ∀ L N : ℕ, ∃ B, ∀ b, B≤b → t∣b → ∃ n≥N, Echo k M L n b := by
  obtain ⟨r,t,u,pt,res⟩ := repeatable hk hm
  refine ⟨t,pt,?_⟩
  intro L N
  let s := k.factorial*M
  have ps : 0<s := Nat.mul_pos (Nat.factorial_pos k) hm
  let c := (2^L+1)*(s*k)+N+k+1
  let x := r+c*s
  have ahead := Nat.le_mul_of_pos_right c ps
  have large : (2^L+1)*(s*k)<x+1 := by unfold x c at *;omega
  have low : N≤x ∧ k<x := by unfold x c at *;omega
  have m : x ≡ r [MOD s] := Nat.add_mul_mod_self_right _ _ _
  refine ⟨max (max L u) (ways x k),?_⟩
  intro b big multiple
  have strong : ways x k≤2^b := (by omega : ways x k≤b).trans Nat.lt_two_pow_self.le
  obtain ⟨n,late,align,above,near⟩ := cross hk ps _ _ large strong
  obtain ⟨length,top⟩ := high_digits (by omega : L≤b) above near
  refine ⟨n,low.1.trans late,low.2.trans_le late,by omega,above,length,top,
    res n b (align.trans m) (by omega) multiple,?_⟩
  intro hit
  obtain ⟨_,i,h⟩ := (power_iff _ _).mp hit
  rw [h,Nat.log2_two_pow] at length
  exact above.ne (by rw [h,length])

theorem arbitrarily_late (hk : 0<k) (hm : 0<M) (L N : ℕ) :
    ∃ n≥N, ∃ b≥N, Echo k M L n b := by
  obtain ⟨t,pos,law⟩ := all_large_multiples hk hm
  obtain ⟨B,go⟩ := law L N
  have full := Nat.le_mul_of_pos_left (B+N) pos
  obtain ⟨n,late,e⟩ := go (t*(B+N)) (by omega) (dvd_mul_right _ _)
  exact ⟨n,late,_,by omega,e⟩

-- A single exponent fools every member of any fixed, finite list,
-- even if we keep extra low bits and a chosen number of high digits.
theorem family (hk : 0<k) (ms : Finset ℕ) (ok : ∀ m∈ms, 0<m) (L d N : ℕ) :
    ∃ n≥N, ∃ b≥N, Echo k (2^d) L n b ∧ ∀ m∈ms, ways n k ≡ 2^b [MOD m] := by
  have good : 0<∏ m∈ms, m := Finset.prod_pos ok
  obtain ⟨n,h,b,t,a,l,v,e,r,c,neg⟩ :=
    arbitrarily_late hk (Nat.mul_pos (Nat.two_pow_pos d) good) L N
  refine ⟨n,h,b,t,⟨a,l,v,e,r,c.of_dvd (dvd_mul_right _ _),neg⟩,?_⟩
  exact fun m mem => c.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id mem) _)

end Window.Meters
