import BoundaryA
import BoundaryB
import BoundaryC

namespace Window.Growing
open Window.K Window.Meters

def grow (d : ℕ) (xs : List ℕ) : ℕ → List ℕ
  | 0 => xs
  | j+1 => projected 24 (d+j) (grow d xs j)

theorem extend_list (d u : ℕ) (xs : List ℕ) (e : endings 24 d=xs) :
    endings 24 (d+u)=grow d xs u := by
  induction u with
  | zero => exact e
  | succ j ih => rw [show d+j.succ=d+j+1 by omega,endings,grow,ih]

def attempts (m b W : ℕ) (rows misses : List ℕ) :=
  (List.range (W+1)).all fun i =>
    (misses.contains i || testRow m b (W-i) i (rows[i]?.getD 0))

theorem verified {m b W : ℕ} {rows misses : List ℕ} (limit : W≤b)
    (cover : attempts m b W rows misses=true)
    (bad : ∀ i∈misses, ∀ n, ¬Echo 24 (2^i*m) (W-i) n b)
    (d : ℕ) (le : d≤W) :
    (∃ n, Echo 24 (2^d*m) (W-d) n b) ↔ d∉misses := by
  refine ⟨fun ⟨n,e⟩ h => bad d h n e,?_⟩
  intro a
  have ok := List.all_eq_true.mp cover d (List.mem_range.mpr (Nat.lt_succ_of_le le))
  change (misses.contains d || testRow m b (W-d) d _)=true at ok
  rw [Bool.or_eq_true,List.contains_iff_mem] at ok
  exact ⟨_,testified (ok.resolve_left a) le_rfl (by omega)⟩

-- Each ruled-out split gets an independently checked lower cutoff
-- for the closest row that meets all its modular conditions.
theorem impossible {m b W d first last u v : ℕ} {xs ys : List ℕ}
    (odd : Odd m) (big : 1<m)
    (list : ∀ {n}, ways n 24 ≡ 2^b [MOD m] → Listed m xs n)
    (low : endings 24 d=ys)
    (w : Weights m (2^(4+d)) u v)
    (side : d≤b)
    (point : crossesAt b (W-d) first last=true)
    (late : delayed (m*2^(4+d)) first last (combine m (2^(4+d)) u v xs ys)=true)
    (n : ℕ) : ¬Echo 24 (2^d*m) (W-d) n b := by
  intro e
  have small := low_list (pay_low e side)
  rw [low,show (24:ℕ).log2=4 by decide] at small
  have cop := (Nat.coprime_two_left.mpr odd).symm.pow_right (4+d)
  have two := Nat.one_lt_pow (by omega : 4+d≠0) (by decide : 1<2)
  have m1 := list (e.2.2.2.2.2.1.of_dvd (dvd_mul_left _ _))
  have all := listed_joint cop big two w m1 small
  exact no_room (Nat.mul_pos odd.pos (Nat.two_pow_pos _)) e all point late

end Window.Growing
