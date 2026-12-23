import LastDigits

/- The last two differences, together with the k-ending bound, give
   a uniform spacing result. No successful forest or root hypothesis. -/
namespace Window.Difference
open Window.K Window.Warning Window.Cover Finset

def cost (k : ℕ) := k*(k.log2+2)
def start (k : ℕ) := cost k + penalty k

theorem to_choose (n k : ℕ) : K.choose n k=n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [K.choose,Nat.choose_succ_succ,ih,ih]

theorem last_column (n k : ℕ) : n.choose k ≤ ways n k := by
  rw [←to_choose]
  cases k with
  | zero => simp [K.choose,zero_limit]
  | succ k => rw [increment];omega

-- At a hit, n is already beyond 2k. The falling product has k terms,
-- each at least n/2. Clear the k! denominator with k^k.
theorem growth (n k : ℕ) (lo : 2*k ≤ n) :
    n^k ≤ 2^cost k * ways n k := by
  have a : n ≤ 2*(n+1-k) := by omega
  have lim : 2^k * k.factorial ≤ 2^cost k := by
    have h := Nat.lt_log2_self (n:=k)
    calc
      _ ≤ 2^k * (2^(k.log2+1))^k := Nat.mul_le_mul_left _
        ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left h.le _))
      _ = _ := by rw [←pow_mul,←pow_add,cost];congr 1;ring
  calc
    _ ≤ (2*(n+1-k))^k := Nat.pow_le_pow_left a _
    _ ≤ 2^k*n.descFactorial k := by rw [mul_pow];exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ ≤ _ := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,←mul_assoc]
      exact Nat.mul_le_mul lim (last_column _ _)

theorem forced_count {n k t h : ℕ} (hk : 2 ≤ k) (wide : start k + (k-1)*h ≤ t)
    (pos : 0<h) (lo : 2^t ≤ n) (hit : Extra n k) :
    0 < t*k-cost k ∧ 2^(t*k-cost k) ∣ ways n k := by
  have p : 0 < (k-1)*h := Nat.mul_pos (by omega) pos
  have large : cost k < t := by unfold start at wide;omega
  have ge : t ≤ t*k := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨_,b,e⟩ := (power_iff _ _).mp hit
  have bound := (Nat.pow_le_pow_left lo k).trans
    (growth n k (by have := lower_half _ _ hit;omega))
  rw [←pow_mul,e,←pow_add] at bound
  have g := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
  rw [e]
  exact ⟨by omega,Nat.pow_dvd_pow _ (by omega)⟩

theorem ending_length {k t h : ℕ} (hk : 2 ≤ k) (wide : start k + (k-1)*h ≤ t)
    (bpos : 0 < t*k-cost k) {a : End} (ha : a ∈ atlas k (t*k-cost k) 0) : t+h ≤ a.1 := by
  have u := ending_bound hk bpos (mem_book.mp ha).2.2.1
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k-1)
  have e : (t+h)*(k-1) + t = t*k+(k-1)*h := by
    rw [add_mul,add_right_comm,←Nat.mul_succ,show (k-1).succ=k by omega,Nat.mul_comm h]
  unfold start at wide
  omega

theorem band {k t h : ℕ} (hk : 2 ≤ k) (wide : start k + (k-1)*h ≤ t)
    (pos : 0<h) (s : Finset ℕ)
    (hits : ∀ n ∈ s, 2^t ≤ n ∧ n < 2^(t+h) ∧ Extra n k) : s.card ≤ k := by
  let b := t*k-cost k
  have item (n : ℕ) : ∃ a : End, n ∈ s → a ∈ atlas k b 0 ∧ Fits a n := by
    by_cases hn : n ∈ s
    · obtain ⟨low,_,hit⟩ := hits n hn
      have d := (forced_count hk wide pos low hit).2
      obtain ⟨a,ha,f⟩ := (zero_ending k b n (by omega)).mp d
      exact ⟨a,fun _ => ⟨ha,f⟩⟩
    · exact ⟨(0,0),fun e => (hn e).elim⟩
  choose f mark using item
  apply le_trans _ (atlas_bound k b 0 (by omega))
  apply card_le_card_of_injOn f (fun n hn => (mark n hn).1)
  intro n hn r hr eq
  obtain ⟨l,h,u⟩ := hits n hn
  have minD := ending_length hk wide (forced_count hk wide pos l u).1 (mark n hn).1
  have maxD := Nat.pow_le_pow_right (by decide : 0<2) minD
  have fit := (mark r hr).2
  rw [←eq] at fit
  have same : n ≡ r [MOD 2^(f n).1] := Eq.trans (mark n hn).2 (Eq.symm fit)
  exact same.eq_of_lt_of_lt (h.trans_le maxD) ((hits r hr).2.1.trans_le maxD)

end Window.Difference
