import AnyLimit

namespace Window.Binary
open Window.K Window.Warning

def targetBits (k u : Nat) := width (along u k).2

def jump (k u : Nat) := first k u (targetBits k u)

theorem jump_spec (k u : Nat) (hk : 0 < k) (lo : k < u) :
    u ≤ jump k u ∧ jump k u < u + span k (targetBits k u) ∧
    2^(width (ways u k)) ∣ ways (jump k u) k ∧
    ∀ n, u ≤ n → 2^(width (ways u k)) ∣ ways n k → jump k u ≤ n := by
  have e : 2^(width (ways u k)) = 2^(targetBits k u) := by rw [targetBits,along_exact]
  rw [e]
  exact first_spec _ _ _ hk (Nat.le_of_lt lo)

theorem no_skip (k u n : Nat) (hk : 0 < k) (lo : k < u) (ge : u ≤ n)
    (hit : Extra n k) : jump k u ≤ n := by
  apply (jump_spec k u hk lo).2.2.2 n ge
  obtain ⟨_,b,h⟩ := (power_iff _ _).mp hit
  have bound := ways_mono_runs k u n ge
  rw [h] at bound ⊢
  exact Nat.pow_dvd_pow _ ((width_iff _ _).mpr bound)

theorem fixed_iff (k u : Nat) (hk : 0 < k) (lo : k < u) :
    jump k u = u ↔ Extra u k := by
  constructor
  · intro h
    have d := (jump_spec k u hk lo).2.2.1
    rw [h] at d
    apply (Lift.fixed_iff _ _ lo).mp
    exact Nat.le_antisymm (Nat.le_of_dvd (positive _ _) d)
      ((width_iff _ _).mp (Nat.le_refl _))
  · intro h
    exact Nat.le_antisymm (no_skip _ _ _ hk lo (Nat.le_refl _) h) (jump_spec k u hk lo).1

-- Both constructions solve the same minimum problem on powers of two.
theorem agree (m u : Nat) (lo : 2^m < u) : jump (2^m) u = Lift.jump m u := by
  have a := first_spec (2^m) u (targetBits (2^m) u) (Nat.two_pow_pos _) (Nat.le_of_lt lo)
  have b := Lift.firstMultiple_spec m u (Lift.needBits m u)
  exact Nat.le_antisymm (a.2.2.2 _ b.1 b.2.1) (b.2.2 _ a.1 a.2.2.1)

def walk (k u : Nat) : Nat → Nat
  | 0 => u
  | t+1 => jump k (walk k u t)

theorem walk_progress (k u t : Nat) (hk : 0 < k) (lo : k < u) :
    u ≤ walk k u t ∧ (Extra (walk k u t) k ∨ u+t ≤ walk k u t) := by
  induction t with
  | zero => exact ⟨Nat.le_refl _, Or.inr (Nat.le_refl _)⟩
  | succ t ih =>
    have above : k < walk k u t := Nat.lt_of_lt_of_le lo ih.1
    have ge := (jump_spec k _ hk above).1
    have h := fixed_iff k _ hk above
    rw [walk]
    refine ⟨Nat.le_trans ih.1 ge,?_⟩
    by_cases same : jump k (walk k u t) = walk k u t
    · rw [same];exact Or.inl (h.mp same)
    · have p := ih.2.resolve_left (fun x => same (h.mpr x))
      exact Or.inr (by omega)

theorem complete_interval (k u last : Nat) (hk : 0 < k)
    (lo : k < u) (le : u ≤ last) :
    (∃ n, u ≤ n ∧ n ≤ last ∧ Extra n k) ↔ walk k u (last-u+1) ≤ last := by
  constructor
  · rintro ⟨n,hn,upper,h⟩
    have all (t : Nat) : walk k u t ≤ n := by
      induction t with
      | zero => exact hn
      | succ t ih =>
        rw [walk]
        exact no_skip _ _ _ hk (Nat.lt_of_lt_of_le lo (walk_progress k u t hk lo).1) ih h
    exact Nat.le_trans (all _) upper
  · intro below
    have r := walk_progress k u (last-u+1) hk lo
    exact ⟨_,r.1,below,r.2.resolve_right (by omega)⟩

-- An odd allowance can stop after the complete divisor bound.
theorem stop_odd (m u : Nat) (pos : 0 < m) (lo : 2*m+1 < u)
    (beyond : Odd.bound m ≤ jump (2*m+1) u) :
    ∀ n, u ≤ n → ¬Extra n (2*m+1) := by
  intro n ge hit
  have next := no_skip _ _ _ (by omega) lo ge hit
  have high := Nat.le_of_dvd (show 0 < Odd.bound m from Nat.mul_pos (Odd.common_pos m) (Nat.two_pow_pos _)) (Odd.compact_divisor m n pos hit)
  omega

end Window.Binary
