import Rate
namespace Window.Witness

-- If the later row is an actual hit, its slope is k.
theorem toward_hit {k : ℕ} (hk : 3≤k) (q : ℕ) :
    Pays k (k-1) q ↔ k+1<2*q := by
  rw [rate_iff,Nat.sub_add_cancel (by omega : 1≤k)]
  have e : k-1+1=k := Nat.sub_add_cancel (by omega : 1≤k)
  constructor
  · intro h
    by_contra! small
    have p := Nat.mul_le_mul_left (k-1) small
    nlinarith
  · intro h
    have p := Nat.mul_le_mul_left (k-1) (show k+2≤2*q from h)
    nlinarith

-- Matching the same rate on both sides takes one extra unit in
-- the numerator of the strict threshold.
theorem toward_same {q : ℕ} (pq : 0<q) (k : ℕ) :
    Pays k (q-1) q ↔ k+2<2*q := by
  rw [rate_iff,Nat.sub_add_cancel pq,Nat.mul_comm _ q,Nat.mul_lt_mul_left pq]
  omega

theorem nine (u : ℕ) : Pass 16 15 u (9*u) ↔ 311380≤u :=
  length_iff (N:=311379) (by decide +kernel) (by decide +kernel) _

theorem ten (u : ℕ) : Pass 16 15 u (10*u) ↔ 34952≤u :=
  length_iff (N:=34951) (by decide +kernel) (by decide +kernel) _

theorem same16 (u : ℕ) : Pass 16 9 u (10*u) ↔ 63488≤u :=
  length_iff (N:=63487) (by decide +kernel) (by decide +kernel) _

theorem first16 (a : ℕ) :
    (∃ N, ∀ v≥N, Possible 16 15 5 a v) ↔ 7458≤a :=
  exact_minimum (b:=7457) (by decide) (by decide) (by decide +kernel) (by decide +kernel) a

theorem no_nine_same (u : ℕ) : ¬Pass 16 8 u (9*u) := by
  intro h
  have fail := floor_test h
  unfold entry Window.Roots.perStep at fail
  omega

end Window.Witness
