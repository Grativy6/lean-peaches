import Exact

/-! Closed forms. d = e+1, R = r+1. A slack s gives d+s questions. -/
namespace Mailing

def extra (d : ℕ) := (2*d+2)/3 + if d = 1 ∨ d%6 = 3 then 1 else 0
def firstLength (d : ℕ) := if d < 3 then d else 3*(d/3)

theorem two_lower {d s : ℕ} (yes : rule 1 d s) : extra d ≤ s := by
  rw [rule] at yes
  obtain ⟨a,ok,last⟩ := yes
  rw [rule] at last
  simp only [admissible,limit,safe,Nat.mul_zero,Nat.zero_add,Nat.one_mul] at ok last
  unfold extra
  split <;> omega

theorem two_upper {d s : ℕ} (room : extra d ≤ s) :
    admissible 0 d s (firstLength d) ∧ rule 0 (d-firstLength d) s := by
  rw [rule]
  unfold extra at room
  simp only [admissible,limit,safe,Nat.mul_zero,Nat.zero_add,Nat.one_mul]
  unfold firstLength
  have span := Nat.mod_add_div d 6
  have small : d%6 ≤ 5 := by omega
  generalize d%6 = t at *
  interval_cases t <;> split_ifs at * <;> omega

theorem two_price (d s : ℕ) : wins 2 full d (d+s) ↔ extra d ≤ s := by
  rw [exact_rule 1]
  exact ⟨two_lower,fun h => ⟨_,two_upper h⟩⟩

theorem least_extra {r d s : ℕ} (live : 0 < d) (ok : rule r d s) : 2 ≤ s := by
  induction r generalizing d with
  | zero =>
    rw [rule] at ok
    unfold safe at ok
    omega
  | succ r ih =>
    obtain ⟨a,⟨len,peak,spare,pay⟩,next⟩ := ok
    by_contra! tiny
    unfold safe at spare
    unfold limit at peak pay
    have one : a ≤ 1 := by omega
    by_cases z : a = 0
    · exact tiny.not_ge (ih (d:=d-a) (by omega) next)
    rw [show s-((a+2)/3) = 0 by omega,Nat.mul_zero] at pay
    omega

theorem tight (r d : ℕ) : rule r d 2 ↔ d ≤ 2*r := by
  induction r generalizing d with
  | zero =>
    simp only [rule,safe]
    omega
  | succ r ih =>
    rw [rule]
    constructor
    · rintro ⟨a,⟨_,_,ok,_⟩,rest⟩
      unfold safe at ok
      rw [ih] at rest
      omega
    · intro h
      refine ⟨2,?_,(ih _).mpr (by omega)⟩
      norm_num [admissible,limit,safe]
      omega

theorem open_full : ¬solved full := by
  intro h
  exact (by decide : (0:Name) ≠ 1) (h (0,none) (1,none) trivial trivial)

theorem two_mailings (e h : ℕ) :
    wins 2 full (e+1) h ↔ e+1+extra (e+1) ≤ h := by
  by_cases low : e+1 ≤ h
  · have eq := two_price (e+1) (h-(e+1))
    rw [show e+1+(h-(e+1)) = h by omega] at eq
    rw [eq]
    omega
  exact iff_of_false (fun p => low (min_cost p open_full)) (by omega)

theorem adaptive_limit (r e : ℕ) :
    wins (r+1) full (e+1) (e+3) ↔ e+1 ≤ 2*r :=
  (exact_rule r (e+1) 2).trans (tight r (e+1))

theorem lower {r e h : ℕ} (ok : wins (r+1) full (e+1) h) : e+3 ≤ h := by
  have low := min_cost ok open_full
  have eq := exact_rule r (e+1) (h-(e+1))
  rw [show e+1+(h-(e+1)) = h by omega] at eq
  have := least_extra (by omega) (eq.mp ok)
  omega

#print axioms two_mailings
#print axioms adaptive_limit
end Mailing
