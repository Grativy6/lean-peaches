import Shrink

namespace Window.Delay
open Stripes Finset Window.Narrow Window.Warning

-- Reaching a specified later level lets us use the previous loss
-- before starting the next construction, even if their sites change.
theorem refine_after {p q R k : ℕ} (le : p≤q) (sm : R<2^p) (eq : k%2^q=R) :
    k%2^p=R := by
  rw [←Nat.mod_mod_of_dvd k (Nat.pow_dvd_pow _ le),eq,Nat.mod_eq_of_lt sm]

theorem descend_many (h : ℕ) {r b : ℕ} (start : 5≤r) (sm : b<2^r) :
    ∃ p R, r≤p ∧ R<2^p ∧ ∀ k : ℕ, k%2^p=R →
      k%2^r=b ∧ available k p+2*h ≤ available k r := by
  induction h generalizing r b with
  | zero => exact ⟨r,b,le_rfl,sm,fun k eq => ⟨eq,by simp⟩⟩
  | succ h ih =>
    obtain ⟨p,R,d,deep,fit,big,low,forced⟩ := Stripes.Lift.force start sm
    let u := max p (d+1)
    have a : p≤u := le_max_left _ _
    have v : d+1≤u := le_max_right _ _
    have grown := fit.trans_le (Nat.pow_le_pow_right (by decide : 0<2) a)
    obtain ⟨q,t,le,size,rule⟩ := ih (by omega : 5≤u) grown
    refine ⟨q,t,by omega,size,?_⟩
    intro k rem
    obtain ⟨match_u,after⟩ := rule k rem
    obtain ⟨first,loss⟩ := forced k (refine_after a fit match_u)
    have gap := single_drop low loss
    have before := decreasing k big.le
    have middle := decreasing k v
    exact ⟨first,by omega⟩

-- Both numbers are chosen together. One is a modulus width for k,
-- the other is the depth after which every search level is cheaper.
theorem permanent (h r b : ℕ) (sm : b<2^r) :
    ∃ p R, r≤p ∧ R<2^p ∧ ∀ k : ℕ, k%2^p=R →
      k%2^r=b ∧ ∀ d≥p, available k d+2*h≤k := by
  let s := max 5 r
  have le : r≤s := le_max_right _ _
  have ws := sm.trans_le (Nat.pow_le_pow_right (by decide : 0<2) le)
  obtain ⟨p,R,grown,fit,rule⟩ := descend_many h (le_max_left 5 r) ws
  refine ⟨p,R,le.trans grown,fit,?_⟩
  intro k eq
  obtain ⟨old,loss⟩ := rule k eq
  refine ⟨refine_after le sm old,?_⟩
  intro d hd
  exact (Nat.add_le_add_right (decreasing k hd) _).trans (loss.trans (at_most k s))

theorem local_ceiling {k d h : ℕ} (hk : 0<k) (gap : available k d+2*h≤k)
    (s : Finset ℕ) (hits : ∀ n∈s, 2^d≤n ∧ n<2^(d+1) ∧ Extra n k) :
    spent k d+2*h≤k ∧
    (branches k d).length+(hidden k d).length+2*h≤k ∧
    s.card+2*(hidden k d).length+2*h≤k := by
  have := price hk d
  have := delay_subsidy hk d
  have := allocation hk s hits
  omega

end Window.Delay
