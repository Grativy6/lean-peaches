import Keys
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Six possible numerical addresses in three complementary pairs.
The true pair starts absent. An optional additional address is lost
once, before the questions. A delivered reply is always accurate. -/
namespace Mailing
open Finset

abbrev Name := Fin 3
abbrev Slot := Name × Bool
abbrev World := Name × Option Slot
abbrev Pool := World → Prop
abbrev Batch := Slot → ℕ
abbrev Mask := Slot → Bool

def yes (w : World) (x : Slot) := decide (w.1 ≠ x.1 ∧ w.2 ≠ some x)
def full : Pool := fun _ => True
def solved (S : Pool) := ∀ u v, S u → S v → u.1 = v.1
def child (S : Pool) (k : Mask) (w : World) : Pool :=
  fun v => S v ∧ ∀ x, k x = true → yes v x = yes w x

def size (m : Batch) := ∑ x, m x
def missed (m : Batch) (k : Mask) := ∑ x, if k x then 0 else m x
def heard (m : Batch) (k : Mask) := ∑ x, if k x then m x else 0

theorem partition (m : Batch) (k : Mask) : heard m k + missed m k = size m := by
  unfold heard missed size
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  split <;> simp

theorem mass_pair (m : Batch) :
    size m = (m (0,false)+m (0,true)) + (m (1,false)+m (1,true)) +
      (m (2,false)+m (2,true)) := by
  rw [size,Fintype.sum_prod_type]
  simp [Fin.sum_univ_succ]
  omega

/-- d is one plus the number of blanks still possible. At d = 0 we
encode an unreachable branch. Partial blanks on repeated questions do
not require a separate branch. Keep one delivered answer per address
and charge only addresses where every answer was erased. -/
def wins : ℕ → Pool → ℕ → ℕ → Prop
  | 0, S, d, _ => d = 0 ∨ solved S
  | r+1, S, d, h => d = 0 ∨ ∃ m : Batch, size m ≤ h ∧
      ∀ (k : Mask) (w : World), missed m k < d →
        wins r (child S k w) (d - missed m k) (h - size m)

theorem unreachable (r : ℕ) (S : Pool) (h : ℕ) : wins r S 0 h := by
  cases r <;> exact Or.inl rfl

theorem early {S : Pool} (done : solved S) (r d h : ℕ) : wins r S d h := by
  induction r generalizing S d h with
  | zero => exact Or.inr done
  | succ r ih =>
    refine Or.inr ⟨fun _ => 0,by simp [size],?_⟩
    exact fun k w _ => ih (fun u v a b => done u v a.1 b.1) _ _

theorem restrict {r d h : ℕ} {S T : Pool} (win : wins r S d h)
    (sub : ∀ v, T v → S v) : wins r T d h := by
  induction r generalizing S T d h with
  | zero =>
    rcases win with z|a
    · exact Or.inl z
    exact Or.inr (fun u v x y => a u v (sub _ x) (sub _ y))
  | succ r ih =>
    rcases win with z|⟨m,len,more⟩
    · exact Or.inl z
    exact Or.inr ⟨m,len,fun k w a => ih (more k w a) (fun v g => ⟨sub v g.1,g.2⟩)⟩

theorem silent (S : Pool) (w : World) : child S (fun _ => false) w = S := by
  funext v
  simp [child]

theorem blank_path {r d h : ℕ} {S : Pool} {m : Batch}
    (more : ∀ k w, missed m k < d → wins r (child S k w) (d-missed m k) (h-size m)) :
    wins r S (d - size m) (h-size m) := by
  by_cases small : size m < d
  · have lose : missed m (fun _ => false) = size m := by simp [missed,size]
    have t := more (fun _ => false) (0,none) (lose.trans_lt small)
    rwa [silent,lose] at t
  rw [Nat.sub_eq_zero_of_le (by omega)]
  exact unreachable ..

theorem min_cost {r d h : ℕ} {S : Pool} (win : wins r S d h) (openQ : ¬solved S) : d ≤ h := by
  induction r generalizing d h with
  | zero => rcases win with h|h <;> simp_all
  | succ r ih =>
    rcases win with z|⟨m,len,more⟩
    · omega
    have := ih (blank_path more)
    omega

theorem retained_le {r d h : ℕ} {S : Pool} {m : Batch}
    (len : size m ≤ h)
    (more : ∀ k w, missed m k < d → wins r (child S k w) (d-missed m k) (h-size m))
    {k : Mask} {w : World} (tie : ¬solved (child S k w)) :
    heard m k + d ≤ h := by
  have eq := partition m k
  by_cases er : missed m k < d
  · have := min_cost (more k w er) tie
    omega
  omega

end Mailing
