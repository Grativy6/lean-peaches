import Climb

namespace Window.Samples
open Window.K Window.Warning

-- A hit on [Q, Q² * 4 / p) is completely determined by one of p
-- low remainders, for every power-of-two allowance p at least two.
def edge (m j : ℕ) := stride m (precision j)

theorem edge_step (m j : ℕ) : edge m (j+1)*2^m = 4*edge m j^2 := by
  rw [edge,edge,stride,stride,precision_next,←Nat.pow_add,←Nat.pow_mul,
    show 4 = (2:ℕ)^2 by decide,←Nat.pow_add]
  congr 1
  omega

theorem edge_large (n m j : ℕ) (pos : 0<m) (lo : edge m j ≤ n) :
    2^(precision (j+1)-1) < ways n (2^m) := by
  have pair : 2*choose n 2 + n = n*n := by
    have x := adjacent n 0
    have y := adjacent n 1
    have e : choose n 0 = 1 := by rw [choose]
    grind
  have cost : n*n < 2*ways n 2 := by
    rw [increment n 1,one_count]
    change n*n < 2*(n+1+choose n 2)
    omega
  have mono (k : ℕ) (h : 2 ≤ k) : ways n 2 ≤ ways n k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : k+1=2
      · rw [e]
      rw [increment n k]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)
  have p : 2 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤m from pos)
  apply Nat.lt_of_mul_lt_mul_left (a:=2)
  apply lt_of_le_of_lt _ (lt_of_lt_of_le cost (Nat.mul_le_mul_left _ (mono _ p)))
  have h := Nat.mul_le_mul lo lo
  unfold edge stride at h
  rw [←Nat.pow_add] at h
  apply le_trans _ h
  rw [←Nat.pow_succ',precision_next]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem band_hit (n m j : ℕ) (pos : 0<m) (lo : edge m j ≤ n)
    (hit : Extra n (2^m)) : 2^precision (j+1) ∣ ways n (2^m) := by
  have e := edge_large n m j pos lo
  obtain ⟨_,b,h⟩ := (power_iff _ _).mp hit
  rw [h] at e ⊢
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp e
  exact Nat.pow_dvd_pow _ (by omega)

theorem forced_row (n m j : ℕ) (pos : 0<m)
    (lo : edge m j ≤ n) (hi : n < edge m (j+1)) (hit : Extra n (2^m)) :
    n = climb m (n%2^m) (j+1) := by
  have e := (climb_iff m (j+1) n).mp (band_hit _ _ _ pos lo hit)
  exact (Nat.mod_eq_of_lt hi).symm.trans e

theorem band_injective (n r m j : ℕ) (pos : 0<m)
    (lo : edge m j ≤ n) (hi : n < edge m (j+1))
    (lo' : edge m j ≤ r) (hi' : r < edge m (j+1))
    (hit : Extra n (2^m)) (hit' : Extra r (2^m)) (same : n%2^m=r%2^m) : n=r := by
  exact (forced_row n m j pos lo hi hit).trans
    ((congrArg (fun t => climb m t (j+1)) same).trans (forced_row r m j pos lo' hi' hit').symm)

theorem band_card (m j : ℕ) (pos : 0<m) (s : Finset ℕ)
    (h : ∀ n ∈ s, edge m j ≤ n ∧ n < edge m (j+1) ∧ Extra n (2^m)) : s.card ≤ 2^m := by
  rw [←Finset.card_range (2^m)]
  apply Finset.card_le_card_of_injOn (fun n => n%2^m)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)))
  intro n hn r hr
  exact band_injective n r m j pos (h _ hn).1 (h _ hn).2.1 (h _ hr).1
    (h _ hr).2.1 (h _ hn).2.2 (h _ hr).2.2

theorem has_band (n m : ℕ) (lo : 2^m ≤ n) : ∃ j, edge m j ≤ n ∧ n < edge m (j+1) := by
  have big (j : ℕ) : j ≤ precision j := by
    induction j with
    | zero => simp
    | succ j ih => rw [precision_next];omega
  have ex : ∃ j, n < edge m j :=
    ⟨n.log2+1,Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide : 0<2) ((big _).trans (Nat.le_add_left _ m)))⟩
  let j := Nat.find ex
  have first : n < edge m j := Nat.find_spec ex
  have jp : 0 < j := by
    by_contra! le
    rw [Nat.eq_zero_of_le_zero le] at first
    exact Nat.not_lt.mpr lo first
  refine ⟨j-1,le_of_not_gt (Nat.find_min ex (by change j-1 < j;omega)),?_⟩
  rwa [Nat.sub_add_cancel jp]

theorem every_dyadic_hit (n m : ℕ) (pos : 0<m) (hit : Extra n (2^m)) :
    ∃ j, n = climb m (n%2^m) (j+1) := by
  obtain ⟨j,lo,hi⟩ := has_band n m (Nat.le_of_lt ((power_iff _ _).mp hit).1)
  exact ⟨j,forced_row _ _ _ pos lo hi hit⟩

end Window.Samples
