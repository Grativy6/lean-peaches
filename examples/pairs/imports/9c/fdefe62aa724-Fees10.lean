import Less10
namespace Window.Digit
open Finset Seven BinarySlices.Ticket

set_option maxHeartbeats 25000000
set_option maxRecDepth 14000
def check (f : ℕ → ℕ → Bool) (q : ℕ) := (pivots q).any (f q)

theorem no_one : (List.range 12).any (check single) = false := by decide +kernel
theorem no_pair : (List.range 15).any (check opposite) = false := by decide +kernel

theorem excludes {f : ℕ → ℕ → Bool} {n q a : ℕ}
    (test : (List.range n).any (check f)=false) (lt : q<n) (m : a∈pivots q)
    (ok : f q a=true) : False := by
  have e : (List.range n).any (check f)=true := List.any_eq_true.mpr
    ⟨_,List.mem_range.mpr lt,List.any_eq_true.mpr ⟨_,m,ok⟩⟩
  exact Bool.noConfusion (test.symm.trans e)

theorem pair_price (u : ℕ) : budget flag u ↔ 15≤u := by
  constructor
  · rintro ⟨q,p,h,g,ok⟩
    by_contra! bad
    have a : passes q (g 1) 2 := needed_phase ok (Or.inl rfl)
    have b : passes q (g 1) 8 := needed_phase (h:=8) ok (by unfold phase;decide)
    obtain ⟨f,m,e,v,l⟩ := normalize p (by omega) a
    exact excludes no_pair (by omega) v (double_visible (m 2 a) (m 8 b) e l)
  · exact fun h => ⟨15,by decide,h,informed,one_hint⟩

theorem full_price (u : ℕ) : budget reveal u ↔ 12≤u := by
  constructor
  · rintro ⟨q,p,h,g,ok⟩
    by_contra! bad
    have a : passes q (g 2) 2 := needed_phase ok (Or.inl rfl)
    obtain ⟨f,m,e,v,l⟩ := normalize p (by omega) a
    exact excludes no_one (by omega) v (first_visible (m 2 a) e l)
  · exact fun h => ⟨12,by decide,h,precise,full_hint⟩

end Window.Digit
