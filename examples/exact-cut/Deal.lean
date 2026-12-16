import Guard

/-! For a specified length minimize the heaviest pair and maximize
the smallest sum of counts from two different pairs simultaneously. -/
namespace Mailing

/-- After full sets of six, use the low addresses first, then the
remaining mates. At remainder 4 complete two pairs instead. -/
def tail (r : ℕ) (x : Slot) : ℕ :=
  if r = 4 then if x.1 = 2 then 0 else 1
  else if x.1.val + (if x.2 then 3 else 0) < r then 1 else 0

def deal (a : ℕ) : Batch := fun x => a/6 + tail (a%6) x

theorem tails : ∀ r : Fin 6,
    size (tail r) = r.val ∧
    (∀ i, wt (tail r) i ≤ limit r) ∧
    (∀ x y : Slot, x.1 ≠ y.1 → (2*(r.val/2))/3 ≤ tail r x + tail r y) := by
  decide +kernel

theorem deal_size (a : ℕ) : size (deal a) = a := by
  let r : Fin 6 := ⟨a%6,by omega⟩
  have h : size (tail (a%6)) = a%6 := (tails r).1
  rw [mass_pair] at h ⊢
  simp only [deal]
  omega

theorem deal_weight (a : ℕ) (i : Name) : wt (deal a) i ≤ limit a := by
  let r : Fin 6 := ⟨a%6,by omega⟩
  have h : wt (tail (a%6)) i ≤ limit (a%6) := (tails r).2.1 i
  unfold wt limit at *
  simp only [deal]
  have eq := Nat.mod_add_div a 6
  omega

theorem deal_guard {a z : ℕ} (ok : safe a z) : guard (deal a) z := by
  let r : Fin 6 := ⟨a%6,by omega⟩
  intro x y ne
  have h : (2*(a%6/2))/3 ≤ tail (a%6) x + tail (a%6) y := (tails r).2.2 x y ne
  unfold safe at ok
  simp only [deal]
  have eq := Nat.mod_add_div a 6
  omega

end Mailing
