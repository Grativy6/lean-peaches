import Survivors

namespace Short
open Finset Window Window.Warning Window.K Window.Difference

/-- Choose one place from each of k blocks with a places in each. -/
theorem blocks (n k a : ℕ) (p : 0<a) (h : k*a ≤ n) : a^k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at h
    cases n with
    | zero => omega
    | succ n =>
      apply le_of_mul_le_mul_right _ (by omega : 0<k+1)
      rw [←Nat.add_one_mul_choose_eq,pow_succ,mul_assoc,mul_comm a, mul_comm (n+1)]
      exact Nat.mul_le_mul (ih n (by omega)) (by rw [Nat.succ_mul];exact h)

def width (k : ℕ) := (k-1).log2+1
def start (k : ℕ) := k*width k+fee k
def height (k j : ℕ) := start k+(k-1)*(2^j-1)
def bill (k j : ℕ) := k*start k+k*(k-1)*j

theorem low {n k t h : ℕ} (hk : 2 ≤ k) (wide : start k+(k-1)*h ≤ t)
    (lo : 2^t ≤ n) (hit : Extra n k) :
    2^ticket k (t+h) ∣ ways n k := by
  have w : width k ≤ t := (Nat.le_mul_of_pos_left _ (by omega : 0 < k)).trans
    (by unfold start at wide;omega)
  have pow : k*2^(t-width k) ≤ n := by
    have z : k ≤ 2^width k := by unfold width; have := Nat.lt_log2_self (n:=k-1);omega
    calc
      _ ≤ 2^width k * 2^(t-width k) := Nat.mul_le_mul_right _ z
      _ = 2^t := by rw [←pow_add,Nat.add_sub_of_le w]
      _ ≤ _ := lo
  obtain ⟨_,b,e⟩ := (power_iff _ _).mp hit
  have g := (blocks _ _ _ (Nat.two_pow_pos _) pow).trans (last_column n k)
  rw [e,←pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at g
  rw [e]
  apply Nat.pow_dvd_pow
  have a : (t-width k)*k + k*width k = k*t := by
    rw [Nat.mul_comm _ k,←mul_add,Nat.sub_add_cancel w]
  have c : (k-1)*t+t=k*t := by rw [←Nat.succ_mul,show (k-1).succ=k by omega]
  unfold start at wide
  unfold ticket
  rw [mul_add]
  omega

theorem apartBelow {w : ℕ} {s : Finset ℕ} (hi : ∀ n ∈ s,n < 2^(w+1)) : Apart w s := by
  intro x X y Y ne d
  have e : y ≡ x [MOD 2^(w+1)] := by rw [Nat.modEq_iff_dvd];exact_mod_cast d
  exact ne (e.eq_of_lt_of_lt (hi y Y) (hi x X)).symm

theorem band {k t h : ℕ} (hk : 2 ≤ k) (wide : start k+(k-1)*h ≤ t)
    (s : Finset ℕ) (hits : ∀ n ∈ s, 2^t ≤ n ∧ n < 2^(t+h+1) ∧ Extra n k) : s.card ≤ k := by
  apply cap k (t+h) hk s (apartBelow (fun n N => (hits n N).2.1))
  exact fun n N => low hk wide (hits n N).1 (hits n N).2.2

theorem extend {k t c h : ℕ} (hk : 2 ≤ k) (room : start k+(k-1)*h ≤ t)
    (old : AtMost k t c) : AtMost k (t+(h+1)) (c+k) := by
  intro s claims
  let P := fun n : ℕ => n < 2^t
  have a := old (s.filter P) (by
    intro n hn
    obtain ⟨mem,lt⟩ := mem_filter.mp hn
    exact ⟨lt,(claims _ mem).2⟩)
  have b := band hk room (s.filter fun n => ¬P n) (by
    intro n hn
    obtain ⟨mem,lt⟩ := mem_filter.mp hn
    exact ⟨le_of_not_gt lt,claims _ mem⟩)
  exact (card_filter_add_card_filter_not (s:=s) P).symm.trans_le (Nat.add_le_add a b)

theorem envelope (k j : ℕ) (hk : 2 ≤ k) : AtMost k (height k j) (bill k j) := by
  induction j with
  | zero => simpa [height,bill] using first_band k (start k) hk
  | succ j ih =>
    have steps (i : ℕ) :
        AtMost k (height k j + i*2^j) (bill k j+k*i) := by
      induction i with
      | zero => simpa using ih
      | succ i e =>
        rw [Nat.succ_mul,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
        have next := extend (h := 2^j-1) hk (by unfold height;omega) e
        rwa [Nat.sub_add_cancel (Nat.two_pow_pos _)] at next
    have H : height k (j+1)=height k j+(k-1)*2^j := by
      unfold height
      rw [pow_succ,show 2^j*2-1=2^j-1+2^j by have := Nat.two_pow_pos j;omega,mul_add,add_assoc]
    have P : bill k (j+1)=bill k j+k*(k-1) := by unfold bill;ring
    rw [H,P]
    exact steps _

theorem universal (k N : ℕ) (hk : 2≤k) (s : Finset ℕ)
    (claims : ∀ n ∈ s, n ≤ N ∧ Extra n k) :
    s.card ≤ bill k (N.log2.log2+1) := by
  apply envelope k (N.log2.log2+1) hk
  intro n hn
  obtain ⟨le,h⟩ := claims _ hn
  have u : 0 < start k := by unfold start width;positivity
  have bound := Nat.le_mul_of_pos_left (2^(N.log2.log2+1)-1) (by omega : 0 < k-1)
  have d : N.log2 < height k (N.log2.log2+1) := by
    unfold height
    have := Nat.lt_log2_self (n:=N.log2)
    omega
  exact ⟨le.trans_lt (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide : 0<2) d)),h⟩

theorem sparse (k : ℕ) : Sparse k ↔ 2 ≤ k := by
  refine ⟨(sparse_iff k).mp,fun hk => ⟨bill k 1,k*(k-1),?_⟩⟩
  intro N s hits
  have u := universal k N hk s hits
  rwa [show bill k (N.log2.log2+1)=bill k 1+k*(k-1)*N.log2.log2 by unfold bill; ring] at u

end Short
