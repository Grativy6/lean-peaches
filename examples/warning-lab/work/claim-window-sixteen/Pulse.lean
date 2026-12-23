import OddRows

/- Move the run count by p * 2^s, with p a power of two and k < 2p.
   At precision s+1 just one binomial term can remain visible. -/
namespace Window.Warning.Lift
open Window.K

private theorem strip (j m s y : Nat) (pos : 0 < j) (cap : ¬ 2^m ∣ j)
    (h : 2^(m+s) ∣ j*y) : 2^(s+1) ∣ y := by
  cases m with
  | zero => exact False.elim (cap (Nat.one_dvd _))
  | succ m =>
    obtain ⟨a,e⟩ := h
    have dj : j ∣ a * 2^(m+1+s) := ⟨y,by rw [e,Nat.mul_comm a]⟩
    obtain ⟨b,hb⟩ := trim_twos dj cap
    refine ⟨b,Nat.mul_left_cancel pos ?_⟩
    rw [e,show m+1+s=m+(s+1) by omega,Nat.pow_add]
    rw [Nat.mul_comm (2^(s+1)) b,← Nat.mul_assoc j b,←hb]
    rw [Nat.mul_comm _ a,Nat.mul_assoc]

private theorem lower_index (m j : Nat) (pos : 0 < j)
    (small : j < 2*2^m) (ne : j ≠ 2^m) : ¬ 2^m ∣ j := by
  rintro ⟨b,rfl⟩
  have h : b < 2 := Nat.lt_of_mul_lt_mul_left (by rwa [Nat.mul_comm 2] at small)
  have z : b=0 ∨ b=1 := by omega
  rcases z with rfl|rfl <;> simp_all

private theorem off (m s j : Nat) (pos : 0 < j) (small : j < 2*2^m)
    (ne : j ≠ 2^m) : 2^(s+1) ∣ choose (2^(m+s)) j := by
  have p := Nat.two_pow_pos (m+s)
  obtain ⟨a,ea⟩ := Nat.exists_eq_succ_of_ne_zero (show 2^(m+s) ≠ 0 by omega)
  apply strip j m s _ pos (lower_index m j pos small ne)
  rw [ea]
  cases j with
  | zero => omega
  | succ j =>
    rw [choose, adjacent]
    exact Nat.dvd_mul_right _ _

private theorem previous_odd (m a : Nat) (p : 2^m ∣ a+1)
    (j : Nat) (lt : j < 2^m) : choose a j % 2 = 1 := by
  induction j with
  | zero => simp [choose]
  | succ j ih =>
    have eq : 2 ∣ choose a j + choose a (j+1) := by
      apply strip (j+1) m 0 _ (by omega)
        (fun d => (Nat.not_le.mpr lt) (Nat.le_of_dvd (by omega) d))
      rw [adjacent]
      exact Nat.dvd_trans p (Nat.dvd_mul_right _ _)
    have := ih (by omega)
    omega

private theorem main_entry (m s : Nat) :
    choose (2^(m+s)) (2^m) % 2^(s+1) = 2^s := by
  have h := Nat.two_pow_pos m
  have p := Nat.two_pow_pos (m+s)
  obtain ⟨a,ea⟩ := Nat.exists_eq_succ_of_ne_zero (show 2^(m+s) ≠ 0 by omega)
  obtain ⟨j,ej⟩ := Nat.exists_eq_succ_of_ne_zero (show 2^m ≠ 0 by omega)
  have parity := previous_odd m a (by change 2^m ∣ a.succ; rw [←ea];exact Nat.pow_dvd_pow 2 (by omega)) j (by omega)
  have e : 2^m * choose (2^(m+s)) (2^m) = 2^(m+s) * choose a j := by
    rw [ej,ea,choose,adjacent]
  rw [Nat.pow_add, Nat.mul_assoc] at e
  have u := Nat.mul_left_cancel h e
  rw [←Nat.pow_add] at u
  rw [u,Nat.pow_succ,Nat.mul_mod_mul_left,parity,Nat.mul_one]

private theorem plus {a b c d q : Nat} (ha : a%q=b%q) (hb : c%q=d%q) :
    (a+c)%q=(b+d)%q := by rw [Nat.add_mod,ha,hb,← Nat.add_mod]

private theorem basis (k m s : Nat) (hi : k < 2*2^m) :
    ways (2^(m+s)) k % 2^(s+1) = (1 + if 2^m ≤ k then 2^s else 0) % 2^(s+1) := by
  induction k with
  | zero => simp [zero_limit]
  | succ k ih =>
    rw [increment]
    have r := ih (by omega)
    by_cases eq : k+1 = 2^m
    · rw [ite_eq_left (by omega)]
      rw [ite_eq_right (by omega), Nat.add_zero] at r
      apply plus r
      rw [eq,main_entry,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : s<s+1))]
    · have z := Nat.mod_eq_zero_of_dvd (off m s (k+1) (by omega) hi eq)
      rw [← Nat.add_mod_mod,z,Nat.add_zero,r]
      congr 2
      split <;> split <;> omega

def response (p n k : Nat) := if p ≤ k then ways n (k-p) else 0

private theorem response_step (p n k : Nat) :
    response p (n+1) (k+1) = response p n (k+1) + response p n k := by
  unfold response
  by_cases lo : p ≤ k
  · rw [ite_eq_left lo,ite_eq_left (show p ≤ k+1 by omega),ite_eq_left (show p ≤ k+1 by omega),
        show k+1-p=k-p+1 by omega,ways]
  by_cases edge : p = k+1
  · rw [edge];simp [zero_limit]
  · rw [ite_eq_right lo,ite_eq_right (show ¬ p ≤ k+1 by omega),ite_eq_right (show ¬p ≤ k+1 by omega)]

theorem pulse (n k m s : Nat) (hi : k < 2*2^m) :
    ways (n+2^(m+s)) k % 2^(s+1) =
    (ways n k + 2^s * response (2^m) n k) % 2^(s+1) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.zero_add,basis _ _ _ hi,ways]
    unfold response
    split <;> simp [ways]
  | succ n ih =>
    cases k with
    | zero => simp [zero_limit,response]
    | succ k =>
      have a := plus (ih (k+1) hi) (ih k (by omega))
      rw [Nat.succ_add,ways,ways,response_step,
          Nat.mul_add]
      exact a.trans (congrArg (· % 2^(s+1)) (by omega))

end Window.Warning.Lift
