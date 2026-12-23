import PaidWords
namespace Window.Address
open Window.K Window.Warning

theorem any_paid {n k b d : ℕ} (hit : Late n k b) (le : d≤b) :
    2^d ∣ ways n k := by
  rw [hit.2.2]
  exact Nat.pow_dvd_pow _ le

theorem recover16 {n b d : ℕ} (h : Late n 16 b) (lo : 7≤d) (le : d≤b) :
    out16 d (fromRoot 8 30 8 b)=n%2^(d+4) := by rw [paid16 h,run16 lo (any_paid h le)]

theorem recover18 {n b d : ℕ} (h : Late n 18 b) (lo : 11≤d) (le : d≤b) :
    out18 d (fromRoot 9 11 8 b)=n%2^(d-2) := by rw [paid18 h,run18 lo (any_paid h le)]

theorem recover20 {n b d : ℕ} (h : Late n 20 b) (lo : 9≤d) (le : d≤b) :
    out20 d (fromRoot 10 27 7 b)=n%2^(d-1) := by
  rw [paid20 h,run20 (by omega) (any_paid h le),max_eq_right (by omega : 8≤d-1)]

theorem monotone_limit (n : ℕ) : Monotone (ways n) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [increment]
  omega

-- Leave two spare exponent places. The decoder above only uses the
-- row's divisibility, a short word and the public depth parameter.
theorem enough {n k b : ℕ} (h : Late n k b) (big : 8≤k) :
    n<2^(b-2) := by
  have t := depth_min h
  have m := monotone_limit n (by omega : 2≤k)
  rw [h.2.2] at m
  have low := h.1
  have quad := quadratic n
  have le := Nat.mul_le_mul_left n (by omega : 8≤n+1)
  have eq : 2^b=2^(b-2)*4 := by
    calc
      _ = 2^(b-2+2) := by rw [Nat.sub_add_cancel (by omega : 2≤b)]
      _ = _ := pow_add _ _ _
  omega

theorem complete16 {n b : ℕ} (h : Late n 16 b) :
    out16 b (fromRoot 8 30 8 b)=n := by
  have bnd := depth_min h
  have a := (enough h (by decide)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : b-2≤b+4))
  rw [recover16 h (by omega) le_rfl,Nat.mod_eq_of_lt a]

theorem complete18 {n b : ℕ} (h : Late n 18 b) :
    out18 b (fromRoot 9 11 8 b)=n := by
  have bnd := depth_min h
  rw [recover18 h (by omega) le_rfl,Nat.mod_eq_of_lt (enough h (by decide))]

theorem complete20 {n b : ℕ} (h : Late n 20 b) :
    out20 b (fromRoot 10 27 7 b)=n := by
  have bnd := depth_min h
  have a := (enough h (by decide)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : b-2≤b-1))
  rw [recover20 h (by omega) le_rfl,Nat.mod_eq_of_lt a]

def candidate (k b : ℕ) :=
  match k with
  | 16 => out16 b (fromRoot 8 30 8 b)
  | 18 => out18 b (fromRoot 9 11 8 b)
  | 20 => out20 b (fromRoot 10 27 7 b)
  | _ => 0

theorem exact_candidate (k b : ℕ) (which : k=16 ∨ k=18 ∨ k=20) :
    (∃ n, Late n k b) ↔ Late (candidate k b) k b := by
  refine ⟨?_,fun p => ⟨_,p⟩⟩
  rintro ⟨n,h⟩
  rcases which with rfl|rfl|rfl
  · rwa [candidate,complete16 h]
  · rwa [candidate,complete18 h]
  · rwa [candidate,complete20 h]

end Window.Address
