import SixCaps
import ReflectedPrice

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

theorem head_step (old : 40 ≤ n) (a : ℕ) :
    headAt a (n+1)=headAt a n+2^n := by
  have := Nat.pow_le_pow_right (by decide : 0<2) old
  rw [headAt,headAt,pow_succ];omega

theorem Prefix.no_seed (p : Prefix A a n) (k : ℕ) : ¬Seed k A n := by
  have min : 2*n+3 < A := by
    have h := Nat.mul_le_pow (by decide : (2:ℕ) ≠ 1) (n-1)
    have := p.limits
    rcases eq_or_lt_of_le p.old with eq|le
    · omega
    have above := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 40 ≤ n-1)
    rw [show 2^n=2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at this
    omega
  have past := p.old
  have big := p.limits
  intro seed
  have enough := seed_precision (by omega) seed
  have rem := (p.test k).mp (enough.of_le (by have := three_log A;omega))
  have bit := Nat.mod_lt k (by decide : 0 < 2)
  have price := ((p.both bit).2 k rem).eq
  have cost := (locate (by omega) seed).window.resolve_right (by omega)
  rw [price] at cost
  have := p.info bit
  unfold constantOrder at cost
  omega

theorem Prefix.cap (p : Prefix A a n) (k : ℕ) : symbol k A n ≤ 2 := by
  have all (i : ℕ) (le : 40 ≤ i) : symbol k (headAt a i) i ≤ 2 := by
    induction i,le using Nat.le_induction with
    | base => simpa [headAt] using base_cap p.base (by decide : 14 ≤ 40) k
    | succ j past ih =>
      have prior : Prefix (headAt a j) a j := ⟨past,p.base,rfl⟩
      rw [head_step past]
      exact (last_two le_rfl prior.limits.2.2.2.1 (by omega) ih (prior.no_seed k)).2.1
  exact p.eq.symm ▸ all _ p.old

theorem Prefix.index (p : Prefix A a n) (k : ℕ) (high : 14 ≤ q) (lo : A < 2^q) :
    symbol k A q ≤ 2 := by
  rcases eq_or_lt_of_le p.old with eq|le
  · have same : A=a := by rw [p.eq,← eq];simp [headAt]
    rw [same];exact base_cap p.base high k
  have start : n ≤ q := by
    by_contra! small
    have prov := p.limits
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 40 ≤ n-1)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q ≤ n-1)
    rw [show 2^n=2^(n-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]] at prov
    omega
  exact (stay_left (by omega) p.limits.2.2.2.1 start k).trans (p.cap k)

theorem Prefix.window (p : Prefix A a n) (bit : r < 2) :
    WindowData A (start a r) (rate a r) :=
  p.input bit (fun k _ high lo => p.index k high lo)

open scoped Classical

theorem Row.all {r : ℕ} (p : Prefix A a n) (bit : r < 2)
    (row : Row A (start a r) (rate a r) x C D W)
    (parity : k%2=r) (high : 14 ≤ q) (lo : A < 2^q) :
    loss (cleared k) A q=
      if q=D ∧ k%2^W=x%2^W ∧ ¬sent x C D W k (rate a r) then 2 else 0 := by
  exact row.loss_iff (parity.trans (p.info bit).2.2.1.symm) lo (p.index k high lo)

end Stripes.Lifted
