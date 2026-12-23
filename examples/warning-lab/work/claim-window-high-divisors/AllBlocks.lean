import ElevenControl
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {u r t x y : ℕ}

def fee (u r : ℕ) :=
  if r=2^(u-2) ∨ r=2^(u-1) then 2*u-3 else 2*r.trailingZeros

theorem split_block (lo : 3≤u) (p : 0 < r) (cap : 2*r≤2^u)
    (first : r≠2^(u-2)) (last : r≠2^(u-1)) : r.trailingZeros+3≤u := by
  by_contra! h
  have z := dvd_trans (Nat.pow_dvd_pow (m:=u-2) 2 (by omega : u-2≤r.trailingZeros))
    (true_depth p).1
  obtain ⟨a,A⟩ := z
  have b : 2^u=2^(u-2)*4 := by
    rw [show 4=2^2 by rfl,←pow_add,Nat.sub_add_cancel (by omega : 2≤u)]
  have e : 2^(u-1)=2^(u-2)*2 := by
    rw [←Nat.pow_succ,Nat.succ_eq_add_one];congr 1;omega
  have c : a≤2 := Nat.le_of_mul_le_mul_left (show 2^(u-2)*a≤2^(u-2)*2 by omega)
    (Nat.two_pow_pos _)
  rcases (by omega : a=0 ∨ a=1 ∨ a=2) with h|h|h
  · rw [h,mul_zero] at A;omega
  · rw [h,mul_one] at A;contradiction
  · rw [h,←e] at A;contradiction

theorem full_response (lo : 3≤u) (p : 0 < r) (cap : 2*r≤2^u)
    (ox : Odd x) (oy : Odd y)
    (gate : r=2^(u-2) → mark (u-2) x y%4=2) :
    fee u r ≤ 2*u-3 ∧ Reacts u r x y (fee u r) := by
  by_cases q : r=2^(u-2) ∨ r=2^(u-1)
  · rw [fee,ite_eq_left q]
    refine ⟨le_rfl,?_⟩
    let a := u-2
    have e : u=a+2 := by unfold a;omega
    have z : 1≤a := by omega
    rcases q with h|h
    · have change := quarter_one z ox oy (gate h)
      rw [show 2*u-3=2*a+1 by omega,h,show u-2=a by rfl,e]
      exact change
    · rw [show 2*u-3=2*a+1 by omega,h,show u-1=a+1 by omega,e]
      exact half_step z ox oy
  have j := split_block lo p cap (fun a => q (.inl a)) (fun a => q (.inr a))
  rw [fee,ite_eq_right q]
  exact ⟨by omega,regular j (true_depth p) cap (even_pair ox oy)⟩

theorem quarter_half (u : ℕ) (lo : 3≤u) :
    row u 3=2*allowance u (2^(u-2))+1 := by
  have e : 2^u=2^(u-2)*4 := by
    rw [show 4=2^2 by rfl,←pow_add,Nat.sub_add_cancel (by omega : 2≤u)]
  unfold row allowance
  have := Nat.two_pow_pos u
  omega

theorem compare_full (lo : 3≤u) (p : 0 < r) (cap : 2*r≤2^u)
    (a : Qualifies u r x) (b : Qualifies u r y)
    (gate : r=2^(u-2) → mark (u-2) x y%4=2) : x=y := by
  obtain ⟨bound,law⟩ := full_response lo p cap a.1 b.1 gate
  exact unique_when lo p cap a b bound law

theorem quarter_restriction (lo : 4≤u) (a : Qualifies u (2^(u-2)) x) :
    x=3 ∨ x%4=1 := by
  have lg : 3≤u := by omega
  by_cases h : x%4=1
  · exact .inr h
  have h3 : Extra (row u 3) (allowance u (2^(u-2))) := by
    rw [quarter_half _ lg];exact halfway _
  have cap : 2*2^(u-2) ≤ (2:ℕ)^u := by
    rw [←Nat.pow_succ'];exact Nat.pow_le_pow_right (by decide) (by omega)
  have p := Nat.two_pow_pos (u-2)
  refine .inl (compare_full lg p cap a (eligible lg p (by decide) h3) (fun _ => ?_))
  apply (quarter_at_four (by omega) a.1 (by decide)).mpr
  have := Nat.odd_iff.mp a.1
  omega

end Window.High
