import ShortWitness

namespace Window.Slots
open Window.Settling Window.FiniteHits Window.Difference

theorem wide_scale {k u v : ℕ} (hk : 16≤k) (pu : 0<u) (far : 4*k*u≤v) :
    ∃ t : ℕ, 3≤t ∧ k+1≤7*t ∧ 21*t*u≤v ∧ v+1≤28*t*u := by
  let t := v/(21*u)
  have p : 0<21*u := by omega
  have next : v < (t+1)*(21*u) :=
    lt_of_not_ge fun hi => (Nat.lt_succ_self t).not_ge ((Nat.le_div_iff_mul_le p).mpr hi)
  have less : 4*k < (t+1)*21 := by
    have e := far.trans_lt next
    rw [←Nat.mul_assoc] at e
    exact Nat.lt_of_mul_lt_mul_right e
  have three : 3≤t := by omega
  refine ⟨t,three,by omega,?_,?_⟩
  · rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.div_mul_le_self _ _
  · have e := Nat.mul_le_mul_right u (by omega : (t+1)*21 ≤ 28*t)
    rw [Nat.mul_assoc (t+1)] at e
    exact next.trans_le e

theorem wide_paid {k u : ℕ} (hk : 16≤k) (lo : budget k≤u) :
    3*(16*k+1)+allowance k < (5*k-30)*u := by
  have b : 2*((cost k+2)*(16*k+2)+2+3) ≤ 3*unitCost k := by
    unfold unitCost
    have g := Nat.mul_le_mul_left (cost k+2) (by omega : 2*(16*k+2)+2 ≤ 3*(13*k+1))
    nlinarith
  have p : 0<unitCost k := by unfold unitCost;positivity
  have c := Nat.mul_le_mul_left (16*k+1) b
  have d := Nat.mul_le_mul_right (unitCost k) (by omega : 3*(16*k+1)+4≤2*(5*k-30)*8)
  have e := Nat.mul_le_mul_left (5*k-30) lo
  unfold budget at e
  unfold allowance
  nlinarith only [c,d,p,e]

theorem wide_bill {k t u v : ℕ} (hk : 16≤k) (lo : budget k≤u)
    (pt : 0<t) (floor : 21*t*u≤v) (up : v+1≤28*t*u) :
    let b := (16*k+1)*t*(u+3)+allowance k*t+(v+1)+1
    b + cost k ≤ k*v ∧ b ≤ (k-1)*u*(23*t) := by
  intro b
  have sum := Nat.mul_lt_mul_of_pos_right (wide_paid hk lo) pt
  have eq := Nat.mul_le_mul_right (t*u) (by omega : 5*k-30+1+(16*k+1)+28≤21*k)
  have more : b+t*u ≤ 21*k*t*u := by
    unfold b
    nlinarith only [sum,up,eq]
  have fee : cost k ≤ u := by
    have low := (budget_base hk).trans lo
    unfold threshold at low
    rw [sample_eq] at low
    omega
  have g := Nat.le_mul_of_pos_left u pt
  have e := Nat.mul_le_mul_left k floor
  have c := Nat.mul_le_mul_right (t*u) (by omega : 21*k≤(k-1)*23)
  constructor
  · nlinarith only [more,fee,g,e]
  · nlinarith only [more,c,Nat.zero_le (t*u)]

end Window.Slots
