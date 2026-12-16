import Shapes

/-! Deliver one chosen bit by asking d times. If two bits suffice,
spend at most s extra attempts in a batch of length at most 2s. -/
namespace Mailing
open Finset

def repeatAt (x : Slot) (m : ℕ) : Batch := fun z => if x = z then m else 0

theorem length_one (x : Slot) (m : ℕ) : size (repeatAt x m) = m := by
  simp [size,repeatAt]

theorem loss_one (x : Slot) (m : ℕ) (k : Mask) :
    missed (repeatAt x m) k = if k x then 0 else m := by
  have eq : (fun z => if k z then 0 else repeatAt x m z) =
      (fun z => if x = z then (if k x then 0 else m) else 0) := by
    funext z
    by_cases e : x = z
    · subst z; simp [repeatAt]
    · simp [repeatAt,e]
  rw [missed,eq]
  simp

theorem one_check {x : Slot} {S : Pool} (pin : distinguishes S x)
    {d h : ℕ} (enough : d ≤ h) (r : ℕ) : wins (r+1) S d h := by
  refine Or.inr ⟨repeatAt x d,by rwa [length_one],?_⟩
  intro k w er
  rw [loss_one] at er
  have keep : k x = true := by cases e : k x <;> simp [e] at er ⊢
  refine early (S:=child S k w) ?_ r _ _
  intro u v a b
  exact pin u v a.1 b.1 ((a.2 x keep).trans (b.2 x keep).symm)

def both (x y : Slot) (a : ℕ) : Batch := fun z => repeatAt x a z + repeatAt y a z

theorem length_two (x y : Slot) (a : ℕ) : size (both x y a) = 2*a := by
  unfold size both
  rw [sum_add_distrib,two_mul]
  exact congrArg₂ (· + ·) (length_one x a) (length_one y a)

theorem loss_two (x y : Slot) (a : ℕ) (k : Mask) :
    missed (both x y a) k = (if k x then 0 else a) + (if k y then 0 else a) := by
  rw [←loss_one,←loss_one]
  unfold missed both
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  split <;> simp

theorem two_checks {x y : Slot} {S : Pool} (pins : twoChecks S x y)
    {r d s : ℕ} (room : d ≤ (2*r+1)*s) :
    wins (r+1) S d (d+s) := by
  induction r generalizing d with
  | zero =>
    have price : d ≤ s := by simpa using room
    refine Or.inr ⟨both x y d,by rw [length_two]; omega,?_⟩
    intro k w er
    rw [loss_two] at er
    have keep : k x = true ∧ k y = true := by
      cases a : k x <;> cases b : k y <;> simp [a,b] at er ⊢
    right
    intro u v a b
    exact pins u v a.1 b.1 ((a.2 x keep.1).trans (b.2 x keep.1).symm)
      ((a.2 y keep.2).trans (b.2 y keep.2).symm)
  | succ r ih =>
    let a := min d s
    have lim : a ≤ s := min_le_right _ _
    have other : a ≤ d := min_le_left _ _
    refine Or.inr ⟨both x y a,by rw [length_two]; omega,?_⟩
    intro k w er
    rw [length_two,loss_two]
    rw [loss_two] at er
    cases hx : k x <;> cases hy : k y <;> simp only [hx,hy,Bool.false_eq_true,ite_true,
      ite_false,Nat.add_zero,Nat.zero_add] at er ⊢
    · have short : a = s := by unfold a at *; omega
      have next : d - (a+a) ≤ (2*r+1)*s := by
        have e : (2*(r+1)+1)*s = (2*r+1)*s + 2*s := by ring
        omega
      rw [show d+s-2*a = d-(a+a)+s by omega]
      exact restrict (ih next) (fun _ h => h.1)
    · apply one_check (x:=x) _ (by omega)
      intro u v p q eq
      exact pins u v p.1 q.1 eq ((p.2 y hy).trans (q.2 y hy).symm)
    · apply one_check (x:=y) _ (by omega)
      intro u v p q eq
      exact pins u v p.1 q.1 ((p.2 x hx).trans (q.2 x hx).symm) eq
    · apply early
      intro u v p q
      exact pins u v p.1 q.1 ((p.2 x hx).trans (q.2 x hx).symm)
        ((p.2 y hy).trans (q.2 y hy).symm)

end Mailing
