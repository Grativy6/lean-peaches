import BeyondSquare

/- Count the one extra unit in floor(sqrt(n))+1 before rounding the
   slope of the long-row comparison to a whole number. -/
namespace Earlier
open Window.FactorGap Window.Warning Window.Beyond Window.Center
set_option exponentiation.threshold 1024

def reading (k n : ℕ) := 33*k < 512*(n.sqrt+1)
def uniform (C : ℕ) :=
  ∀ k n, 2^511≤n → reading k n → k^2<C*n

theorem price {k n : ℕ} (long : 2^511≤n) (test : reading k n) : k^2<241*n := by
  have hi : 2048≤n.sqrt := by
    by_contra! small
    rw [Nat.sqrt_lt] at small
    omega
  unfold reading at test
  have first := Nat.pow_le_pow_left test.le 2
  have root := Nat.sqrt_le n
  have room : 512^2*(n.sqrt+1)^2 < 33^2*241*n.sqrt^2 := by
    nlinarith only [hi,Nat.mul_le_mul_left n.sqrt hi]
  nlinarith only [first,room,root]

theorem sharp (C : ℕ) : uniform C ↔ 241≤C := by
  constructor
  · intro all
    let t : ℕ := 2^256
    let x := (512*t)/33
    have square : (t*t).sqrt=t := Nat.sqrt_eq _
    have near : reading x (t*t) := by
      unfold reading
      rw [square]
      unfold x
      omega
    have long : 2^511 ≤ t*t := by unfold t;decide +kernel
    have large : 240*(t*t)≤x^2 := by unfold x t;decide +kernel
    by_contra! low
    exact (all x _ long near).not_ge ((Nat.mul_le_mul_right _ (by omega : C≤240)).trans large)
  · intro high k n long test
    exact (price long test).trans_le (Nat.mul_le_mul_right _ high)

theorem passes {k n : ℕ} (pos : 0<k) (hit : Extra n k) (later : n≠2*k+1)
    (long : 2^511≤n) : reading k n := by
  have large : 2048≤n.sqrt := by
    by_contra! small
    rw [Nat.sqrt_lt] at small
    omega
  unfold reading
  by_cases small : k<8*(n.sqrt+1)
  · omega
  have past := (after_halfway k n pos hit).resolve_left later
  obtain ⟨_,b,h⟩ := (power_iff _ _).mp hit
  have ok := Later.of_power (by omega : 16≤k) (by omega : 3*k<n) h
  have scale := use_scale n (by omega)
  obtain ⟨T,ct,tau⟩ := available n
  have wide : 512≤n.log2+1 := by
    have top := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (long.trans_lt scale.bits)
    omega
  have cheap := pay_long scale wide ct
  exact scale.finish ok tau (by omega) wide

end Earlier
