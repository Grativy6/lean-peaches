import TakeAnotherLook

/- A row-length requirement h needs only k^2 at least C times
   the last row whose length is too small. -/
namespace Earlier
open Window.FactorGap Window.Beyond Window.Warning Window.Center Finset
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

def edge (h : ℕ) := 2^(h-1)-1
def ticket (C h : ℕ) := (C * edge h - 1).sqrt + 1

theorem edge_pos {h : ℕ} (hi : 2≤h) : 0<edge h := by
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤h-1)
  unfold edge;omega

theorem exact_ticket {h C : ℕ} (hi : 2≤h) (pos : 0<C) (k : ℕ) :
    ticket C h ≤ k ↔ C*edge h ≤ k^2 := by
  unfold ticket
  rw [Nat.succ_le_iff,Nat.sqrt_lt,pow_two]
  have := Nat.mul_pos pos (edge_pos hi)
  omega

theorem length_iff {n h : ℕ} (hi : 2≤h) : h≤n.log2+1 ↔ edge h < n := by
  by_cases z : n=0
  · subst n;rw [show Nat.log2 0 = 0 by rfl];omega
  have v := Nat.le_log2 (k:=h-1) z
  unfold edge
  have := Nat.two_pow_pos (h-1)
  omega

def sufficient (C h k : ℕ) :=
  ∀ n : ℕ, k^2<C*n → h≤n.log2+1

theorem exactly {h C : ℕ} (hi : 2≤h) (pos : 0<C) (k : ℕ) :
    sufficient C h k ↔ ticket C h ≤ k := by
  rw [exact_ticket hi pos]
  constructor
  · intro test
    by_contra! lo
    exact lt_irrefl _ ((length_iff hi).mp (test _ lo))
  · intro price n ok
    apply (length_iff hi).mpr
    exact Nat.lt_of_mul_lt_mul_left (price.trans_lt ok)

theorem gain {k n : ℕ} (pos : 0<k) (hit : Extra n k) (late : n≠2*k+1)
    (big : 2^511≤n ∨ ticket (2^46) 512≤k) : k^2<144*n := by
  refine improved pos hit late ?_
  rcases big with long|wide
  · exact long
  have needed := (exact_ticket (by decide : 2≤512) (by decide : 0<2^46) k).mp wide
  have first := ((alternative pos hit).resolve_left late).2
  have bound : edge 512 < n := Nat.lt_of_mul_lt_mul_left (needed.trans_lt first)
  unfold edge at bound;omega

theorem under {h : ℕ} (hi : 561≤h) :
    ticket 144 h ≤ 2^(h/2+4) := by
  apply (exact_ticket (by omega) (by decide : 0<144) _).mpr
  have move := Nat.pow_le_pow_right (by decide : 0<2) (by omega : h-1+8 ≤ (h/2+4)*2)
  rw [pow_add 2 (h-1) 8] at move
  rw [←pow_mul]
  unfold edge
  omega

theorem lower_size {h : ℕ} (hi : 561≤h) :
    2^(h/2+1) ≤ ticket 144 h := by
  have price := (exact_ticket (by omega : 2≤h) (by decide : 0<144) _).mp (le_refl _)
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  have move := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (h/2+1)*2≤h-1+3)
  rw [pow_add 2 (h-1) 3] at move
  rw [←pow_mul]
  have pay := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤h-1)
  unfold edge at price
  omega

theorem launch {h k : ℕ} (hi : 561≤h) (ok : ticket 144 h ≤ k) :
    2^279≤k ∧ h≤k := by
  have from0 := (lower_size hi).trans ok
  refine ⟨(Nat.pow_le_pow_right (by decide : 0<2) (by omega : 279 ≤ h/2+1)).trans from0,?_⟩
  have low := Nat.lt_two_pow_self (n:=h/2)
  rw [pow_succ] at from0
  omega

end Earlier
