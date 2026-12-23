import ContinuationWords

noncomputable section
namespace Stripes.Continue
open Center Density Frequency

variable {a n p d x i k N z j : ℕ}

def highBits (k d : ℕ) := k/2^d%4

theorem low_bits (k d : ℕ) : highBits k d%2=k/2^d%2 :=
  Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)

theorem digit_agree (same : z%2^d=k%2^d) (j : ℕ) :
    z%2^(d+j)=k%2^(d+j) ↔ z/2^d%2^j=k/2^d%2^j := by
  rw [pow_add,Nat.mod_mul,Nat.mod_mul (x:=k),same,Nat.add_left_cancel_iff,
    Nat.mul_right_inj (Nat.two_pow_pos _).ne']

theorem check_down (z a d N p i : ℕ) (hi : checkAt z a d N p i 2) :
    checkAt z a d N p i 1 := hi.of_le (by omega)

/-- One pair of high bits for the second test. Its first bit alone
    decides the first test, uniformly in all further bits. -/
theorem Transfer.indicators (t : Transfer x a n p d) (cover : tri (d+1) ≤ N)
    (short : N < 2^d) (i : ℕ) :
    ∃ u < 4, ∀ k, k%2^d=x%2^d →
      (checkAt k a d N p i 1 ↔ highBits k d%2=u%2) ∧
      (checkAt k a d N p i 2 ↔ highBits k d=u) := by
  have fit : 2 ≤ N := by
    have := (tri_mono (by have := t.terms.1;omega : 2 ≤ d+1)).trans cover
    have : tri 2=3 := by decide
    omega
  obtain ⟨z,_,rem,hit⟩ := t.lift cover short i 2
  refine ⟨highBits z d,Nat.mod_lt _ (by decide),fun k hk => ?_⟩
  have same := rem.trans hk.symm
  have any (j : ℕ) (ok : checkAt z a d N p i j) :
      checkAt k a d N p i j ↔ k/2^d%2^j=z/2^d%2^j := by
    rw [eq_comm (a:=k/2^d%2^j),← digit_agree same,
      ← (t.move rem.symm).same_bits fit short (show Odd (1+2*i) from ⟨i,by omega⟩) same j]
    exact ⟨fun h => h.sub ok,fun h => by simpa [checkAt] using h.add ok⟩
  exact ⟨by rw [low_bits,low_bits];exact any 1 (check_down _ _ _ _ _ _ hit),any 2 hit⟩

def outcome (x y i : ℕ) : ℕ × ℕ :=
  if x%2=y%2 then
    if i%2=x%2 then (2,2) else (1,1)
  else if i=x then (3,1) else if i=y then (1,3) else (1,1)

theorem decode {L R LL RR : Prop} {l r y : ℕ}
    (live : 0 < l) (more : 0 < r)
    (h : Branch L R LL RR (l-1) (r-1))
    (p0 : L ↔ i%2=x%2) (p1 : R ↔ i%2=y%2)
    (q0 : LL ↔ i=x) (q1 : RR ↔ i=y) : (l,r)=outcome x y i := by
  rw [p0,p1,q0,q1] at h
  generalize left : l-1=u at h
  generalize right : r-1=v at h
  unfold outcome
  cases h <;> split_ifs <;> first | omega | (apply Prod.ext <;> dsimp <;> omega)

theorem Transfer.route (t : Transfer x a n p d) (cover : tri (d+2) ≤ N)
    (short : N < 2^d) :
    ∃ u < 4, ∃ v < 4, ∀ k, k%2^d=x%2^d →
      (symbol k (a+2^d) (d+2),symbol k (a+2^d+2^(d+1)) (d+2)) =
        outcome u v (highBits k d) := by
  have enough := (tri_mono (Nat.le_succ _)).trans cover
  obtain ⟨u,low,left⟩ := t.indicators enough short 0
  obtain ⟨v,high,right⟩ := t.indicators enough short 1
  refine ⟨u,low,v,high,fun k rem => ?_⟩
  have now := t.move rem.symm
  have l := now.children cover short 0 (by decide)
  have r := now.children cover short 1 (by decide)
  rw [mul_zero,add_zero] at l
  rw [mul_one] at r
  exact decode (by omega) (by omega) (now.fork cover short)
    (left k rem).1 (right k rem).1 (left k rem).2 (right k rem).2

end Stripes.Continue
