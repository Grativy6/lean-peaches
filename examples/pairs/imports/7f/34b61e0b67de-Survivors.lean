import Separate

namespace Short
open Finset Window Window.Warning Window.K

def fee (k : ℕ) := if k%2=0 then 0 else k/2
def ticket (k w : ℕ) := (k-1)*w+fee k

theorem twice (k x : ℕ) :
    2*(before k+k+(k:ℤ)*x)=k*(2*(x:ℤ)+3-k) := by
  have h := congrArg (fun t : ℕ => (t:ℤ)) (Nat.choose_succ_right_eq k 1)
  simp at h
  cases k with
  | zero => simp [before]
  | succ k =>
    simp only [Nat.succ_sub_one] at h
    push_cast at h
    unfold before
    push_cast
    linear_combination -h

theorem obstruction (k x v : ℕ) (hk : 2 ≤ k)
    (exactV : ¬(2:ℤ)^(v+1) ∣ (k.factorial:ℤ))
    (D : (2:ℤ)^(v+fee k) ∣ before k+k+(k:ℤ)*x)
    (R : (2:ℤ)^(v+fee k) ∣ row k x) : False := by
  by_cases a : k%2=0
  · rw [fee,ite_eq_left a,add_zero] at D
    have e := mul_dvd_mul_left (2 : ℤ) D
    rw [twice,←pow_succ',mul_comm (k:ℤ)] at e
    have odd : ¬ 2 ∣ 2*(x:ℤ)+3-k := by omega
    have h := (Int.prime_two.coprime_iff_not_dvd.mpr odd).pow_left.dvd_of_dvd_mul_left e
    exact exactV (dvd_trans h (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_factorial (by omega) le_rfl)))
  · let h := (k-3)/2
    have kh : k=2*h+3 := by unfold h;omega
    have f : fee k = h+1 := by rw [fee,ite_eq_right a];omega
    have form : before k+k+(k:ℤ)*x = k*((x:ℤ)-h) := by
      apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
      rw [twice]
      have e : (k:ℤ)=2*(h:ℤ)+3 := by omega
      rw [e];ring
    rw [form] at D
    have odd : ¬ 2 ∣ (k:ℤ) := by omega
    have d := (Int.prime_two.coprime_iff_not_dvd.mpr odd).pow_left.dvd_of_dvd_mul_left D
    have M := monic k
    obtain ⟨g,_,e⟩ := (show ∀ t : ℕ, ∃ g : ℕ → ℤ,
        shape (k-1) 1 (before k+k+1*t) g ∧
          ∀ z : ℕ, row k z-row k t=((z:ℤ)-t)*g z from by
      cases k with
      | zero => omega
      | succ j => exact M.2) h
    have dr : (2:ℤ)^(v+fee k) ∣ row k x-row k h := by
      rw [e];exact dvd_mul_of_dvd_left d _
    have q : (2:ℤ)^(v+fee k) ∣ row k h := (dvd_sub_right R).mp dr
    rw [row, saturated h k (by omega),Nat.cast_pow,Nat.cast_ofNat,f,
      show v+(h+1)=v+1+h by omega,pow_add,mul_dvd_mul_iff_right
      (by positivity : (2:ℤ)^h ≠ 0)] at q
    exact exactV q

theorem cap (k w : ℕ) (hk : 2 ≤ k) (s : Finset ℕ) (A : Apart w s)
    (low : ∀ x ∈ s, 2^ticket k w ∣ ways x k) : s.card ≤ k := by
  by_contra! bad
  obtain ⟨x,X⟩ := card_pos.mp (by omega : 0 < s.card)
  let v := multiplicity 2 k.factorial
  have V : (2:ℤ)^v ∣ (k.factorial:ℤ) := by exact_mod_cast pow_multiplicity_dvd 2 k.factorial
  have U : ¬ (2:ℤ)^(v+1) ∣ (k.factorial:ℤ) := by
    exact_mod_cast pow_succ_multiplicity_not_dvd (p:=2) (Nat.factorial_pos k).ne'
  have H : paid s (row k) (v+fee k+(k-1)*w) := by
    intro n hn
    rw [show v+fee k+(k-1)*w=v+ticket k w by unfold ticket;omega,pow_add,row]
    exact mul_dvd_mul V (by exact_mod_cast low n hn)
  apply obstruction k x v hk U
  · have h := monic k
    cases k with
    | zero => omega
    | succ j =>
      rw [Nat.succ_sub_one] at H
      push_cast
      exact diagonal h H A (by omega) (fun y Y => together h H A bad X Y)
  · exact dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ _)) (H _ X)

end Short
