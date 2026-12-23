import ShortBands

/- A global sparse bound for the original paid-bit problem. A block
   of k-1 consecutive exponent intervals doubles the usable exponent
   range, independent of any finite tree, parity or separability. -/
namespace Window.Difference
open Window.K Window.Warning Finset

def AtMost (k t c : ℕ) :=
  ∀ s : Finset ℕ, (∀ n ∈ s, n < 2^t ∧ Extra n k) → s.card ≤ c

def height (k j : ℕ) := start k + (k-1)*2^j
def price (k j : ℕ) := k*height k 0 + k*(k-1)*j

theorem cost_upper (n k : ℕ) : ways n k ≤ (n+1)^k := by
  induction k with
  | zero => simp [zero_limit]
  | succ k ih =>
    have h := Nat.choose_le_pow n (k+1)
    rw [increment,to_choose,pow_succ,mul_add,mul_one,add_comm]
    rw [pow_succ] at h
    exact Nat.add_le_add (h.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))) ih

theorem first_band (k t : ℕ) (hk : 2 ≤ k) : AtMost k t (k*t) := by
  intro s claims
  rw [←card_range (k*t)]
  have labels (n : ℕ) (hn : n ∈ s) : ∃ j, j < k*t ∧ ways n k=2^(j+1) := by
    obtain ⟨lt,hit⟩ := claims _ hn
    obtain ⟨_,b,val⟩ := (power_iff _ _).mp hit
    have hi := (cost_upper n k).trans (Nat.pow_le_pow_left (show n+1≤2^t from lt) k)
    have lo := halfway_divides _ _ hit
    rw [val,←pow_mul,Nat.mul_comm t] at hi
    rw [val] at lo
    have e := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hi
    have p := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp lo
    exact ⟨b-1,by omega,by rwa [show b-1+1=b by omega]⟩
  apply card_le_card_of_injOn (fun n => (ways n k).log2-1)
  · intro n hn
    obtain ⟨j,l,e⟩ := labels n hn
    exact mem_range.mpr (by dsimp only; rw [e,Nat.log2_two_pow,Nat.add_sub_cancel];exact l)
  · intro n hn r hr eq
    obtain ⟨i,_,a⟩ := labels n hn
    obtain ⟨j,_,b⟩ := labels r hr
    dsimp only at eq
    rw [a,b,Nat.log2_two_pow,Nat.log2_two_pow,Nat.add_sub_cancel,Nat.add_sub_cancel] at eq
    have same : ways n k = ways r k := by rw [a,eq,b]
    exact le_antisymm (le_of_not_gt fun lt => (Lift.strict_runs k _ _ (by omega) lt).ne same.symm)
      (le_of_not_gt fun lt => (Lift.strict_runs k _ _ (by omega) lt).ne same)

theorem extend {k t c h : ℕ} (hk : 2≤k) (p : 0<h)
    (room : start k + (k-1)*h ≤ t) (old : AtMost k t c) :
    AtMost k (t+h) (c+k) := by
  intro s claims
  let P := fun n : ℕ => n < 2^t
  have low := old (s.filter P) (by
    intro n hn
    obtain ⟨mem,lt⟩ := mem_filter.mp hn
    exact ⟨lt,(claims _ mem).2⟩)
  have extra := band hk room p (s.filter fun n => ¬P n) (by
    intro n hn
    obtain ⟨mem,lt⟩ := mem_filter.mp hn
    exact ⟨le_of_not_gt lt,claims _ mem⟩)
  exact (card_filter_add_card_filter_not (s:=s) P).symm.trans_le (Nat.add_le_add low extra)

theorem envelope (k j : ℕ) (hk : 2 ≤ k) : AtMost k (height k j) (price k j) := by
  induction j with
  | zero => rw [price,Nat.mul_zero,Nat.add_zero];exact first_band k _ hk
  | succ j ih =>
    have steps (i : ℕ) :
        AtMost k (height k j + i*2^j) (price k j+k*i) := by
      induction i with
      | zero => simpa using ih
      | succ i e =>
        rw [Nat.succ_mul,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
        exact extend hk (Nat.two_pow_pos _) (by rw [height];omega) e
    have H : height k (j+1)=height k j+(k-1)*2^j := by unfold height;ring
    have P : price k (j+1)=price k j+k*(k-1) := by unfold price;ring
    rw [H,P]
    exact steps _

theorem universal (k N : ℕ) (hk : 2≤k) (s : Finset ℕ)
    (claims : ∀ n ∈ s, n ≤ N ∧ Extra n k) :
    s.card ≤ k*height k 0 + k*(k-1)*(N.log2.log2+1) := by
  apply envelope k (N.log2.log2+1) hk
  intro n hn
  obtain ⟨le,h⟩ := claims _ hn
  have bound := Nat.le_mul_of_pos_left (2^(N.log2.log2+1)) (by omega : 0 < k-1)
  have d : N.log2 < height k (N.log2.log2+1) :=
    Nat.lt_log2_self.trans_le (bound.trans (Nat.le_add_left _ _))
  exact ⟨le.trans_lt (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide : 0<2) d)),h⟩

end Window.Difference
