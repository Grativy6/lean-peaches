import Slice
noncomputable section
namespace Window.Cover
open Finset Window.K Window.Warning Window.Warning.Lift

-- For k = 2^m + h, the low m bits r of n pick a branch.
-- Whether a whole extra bit is needed depends only on S_h(r) modulo two.
def live (m k : ℕ) :=
  (range (2^m)).filter fun r => response (2^m) r k % 2 = 1

def deep (k b y : ℕ) :=
  (atlas k b y).filter fun a => a.1 = k.log2+b

theorem response_read (m k n : ℕ) (hi : k < 2*2^m) :
    response (2^m) n k % 2 = response (2^m) (n%2^m) k % 2 := by
  have h := response_fixed m k (n%2^m) (n/2^m) hi
  rwa [Nat.mod_add_div] at h

theorem shift_read (m k n b u : ℕ) (hi : k < 2*2^m) :
    ways (n+u*2^(m+b)) k % 2^(b+1) =
    (ways n k + 2^b*u*(response (2^m) n k%2)) % 2^(b+1) := by
  have h := steps m k n 0 b u hi
  unfold column at h
  rw [Nat.zero_add,Nat.mul_zero,Nat.add_zero,←Nat.mul_assoc,←Nat.pow_add,Nat.mul_comm _ u] at h
  exact h

theorem last_digit (k b y n : ℕ) (hk : 0 < k) (hn : Slice k (b+1) y n) :
    Forces (Slice k (b+1) y) (k.log2+b) n ↔ response (2^k.log2) n k % 2 = 0 := by
  let m := k.log2
  have hi := (Binary.top k hk).2
  constructor
  · intro good
    by_contra! ne
    have odd : response (2^k.log2) n k % 2 = 1 := by omega
    have same := good (n+1*2^(m+b)) (by
      rw [Nat.one_mul]
      exact (Nat.add_mod_right _ _).symm)
    have e : ways n k % 2^(b+1) = ways (n+1*2^(m+b)) k % 2^(b+1) :=
      Eq.trans (Eq.symm hn) same
    rw [shift_read _ _ _ _ _ hi,odd,Nat.mul_one,Nat.mul_one] at e
    have t := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (ways n k) (n:=2^(b+1)))
      (show ways n k + 2^b ≡ ways n k + 0 [MOD 2^(b+1)] from Eq.symm e)
    have d := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (Nat.modEq_zero_iff_dvd.mp t)
    omega
  · intro zero z hz
    have r := hz.of_dvd (Nat.pow_dvd_pow 2 (show k.log2 ≤ k.log2+b by omega))
    have zero' : response (2^k.log2) z k % 2 = 0 := by
      rw [response_read _ _ z hi,←show n%2^k.log2=z%2^k.log2 from r,
        ← response_read _ _ n hi]
      exact zero
    obtain ⟨a,c,e⟩ := Nat.mod_eq_mod_iff.mp hz
    have x := shift_read _ _ n b a hi
    have w := shift_read _ _ z b c hi
    rw [zero,Nat.mul_zero,Nat.add_zero,e] at x
    rw [zero',Nat.mul_zero,Nat.add_zero] at w
    exact Nat.ModEq.trans hn (Eq.trans (Eq.symm x) w)

theorem deep_iff (k b y : ℕ) (hk : 0 < k) {a : End} (ha : a ∈ atlas k (b+1) y) :
    a ∈ deep k (b+1) y ↔ response (2^k.log2) a.2 k % 2 = 1 := by
  obtain ⟨cap,first⟩ := mem_book.mp ha
  have f := earned_iff first (show Fits a a.2 from Nat.mod_eq_of_lt first.1) (k.log2+b)
  rw [last_digit _ _ _ _ hk first.holds] at f
  rw [deep,mem_filter,and_iff_right ha]
  omega

theorem silent_even (m k r x : ℕ) (lo : 2^m ≤ k) (hi : k < 2*2^m) (small : r < 2^m)
    (silent : response (2^m) r k%2 = 0) : column m k r x%2 = 0 := by
  have pos : 0 < r := by
    by_contra! h
    rw [show r=0 by omega,response,ite_eq_left lo] at silent
    contradiction
  have z := steps m k r 0 0 x hi
  rw [silent,Nat.pow_zero,Nat.one_mul,Nat.zero_add,Nat.mul_zero,Nat.add_zero] at z
  refine z.trans ?_
  rw [column,Nat.mul_zero,Nat.add_zero,saturated _ _ (by omega)]
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show 1 ≤ r from pos))

theorem odd_live (k b y n : ℕ) (hk : 0 < k) (odd : y%2=1)
    (hn : Slice k (b+1) y n) : response (2^k.log2) n k%2 = 1 := by
  obtain ⟨lo,hi⟩ := Binary.top k hk
  rw [response_read _ _ _ hi]
  by_contra! ne
  have z := silent_even _ _ _ (n / 2^k.log2) lo hi
    (Nat.mod_lt n (Nat.two_pow_pos k.log2)) (by omega)
  rw [column,Nat.mod_add_div] at z
  have same : y%2 = ways n k%2 :=
    Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (show 1 ≤ b+1 by omega)) hn
  omega

theorem all_deep (k b y : ℕ) (hk : 0 < k) (odd : y%2=1) :
    deep k (b+1) y = atlas k (b+1) y := by
  ext a
  refine ⟨fun h => (mem_filter.mp h).1,fun h => ?_⟩
  exact (deep_iff _ _ _ hk h).mpr (odd_live k b y _ hk odd (mem_book.mp h).2.holds)

end Window.Cover
