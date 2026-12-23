import Handoff
import Mathlib.Tactic

/- A hit can never repeat indefinitely with a fixed stride, even without
   an upper bound on the total number of hits. -/
namespace Window.Live
open Window.Warning Window.Warning.Lift Window.K

def Same (k x y : ℕ) := ∀ t, Extra (x+t) k ↔ Extra (y+t) k

theorem higher_misses {k n b : ℕ} (hk : 0<k) (value : ways n k=2^b) (d : ℕ)
    (pd : 0<d) : ¬ Extra (n+2^(k.log2+(b+1))*d) k := by
  let p := 2^(k.log2+(b+1))
  have lo := Nat.log2_self_le hk.ne'
  have hi : k<2*2^k.log2 := by rw [←pow_succ'];exact Nat.lt_log2_self
  have per : Period 0 k (b+1) (p*d) :=
    (period_iff _ _ _ _ _ lo hi).mpr (dvd_mul_right _ _)
  have rem := per n (Nat.zero_le _)
  have larger : 2^b < ways (n+p*d) k := by
    rw [←value]
    exact (grows n k hk).trans_le (ways_mono_runs _ _ _ (by
      have pos : 0<p*d := Nat.mul_pos (Nat.two_pow_pos _) pd
      omega))
  intro bad
  obtain ⟨_,r,e⟩ := (power_iff _ _).mp bad
  change ways (n+p*d) k=2^r at e
  rw [e] at larger
  have br : b<r := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp larger
  rw [e,value,Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show b+1≤r from br)),
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : b<b+1))] at rem
  exact Nat.ne_of_gt (Nat.two_pow_pos b) rem.symm

theorem step_echo {k x d : ℕ} (e : Same k x (x+d)) {n : ℕ}
    (hn : x≤n) (hit : Extra n k) (c : ℕ) : Extra (n+c*d) k := by
  induction c with
  | zero => simpa using hit
  | succ c ih =>
    have q := e (n+c*d-x)
    rw [show x+(n+c*d-x)=n+c*d by omega,
        show x+d+(n+c*d-x)=n+(c+1)*d by rw [Nat.succ_mul];omega] at q
    exact q.mp ih

theorem separate {k x y n : ℕ} (hk : 0<k) (lt : x<y) (le : x≤n)
    (hit : Extra n k) : ¬ Same k x y := by
  obtain ⟨_,b,v⟩ := (power_iff _ _).mp hit
  intro e
  have s : Same k x (x+(y-x)) := by rwa [Nat.add_sub_of_le lt.le]
  exact higher_misses hk v (y-x) (by omega) (step_echo s le hit _)

theorem same_iff {k x y : ℕ} (hk : 0<k) (lt : x<y) :
    Same k x y ↔ ∀ n≥x, ¬ Extra n k := by
  constructor
  · exact fun same n le hit => separate hk lt le hit same
  · exact fun stop t => iff_of_false (stop _ (by omega)) (stop _ (by omega))

end Window.Live
