import EveryOther
namespace Window.Scale
open Finset Window.Turn Window.EvenRoot

theorem odd_second {m : ℕ} (odd : m%2=1) :
    2 ∣ coeff (2*m) 2-1 := by
  have h := turn (2*m)
  push_cast at h
  have a := congrArg (fun x : ℤ => x % 4) h
  have p : 2*(m:ℤ)%4=2 := by omega
  rw [Int.mul_emod (2*(m:ℤ)*_),Int.mul_emod (2*(m:ℤ)),Int.sub_emod (2*(m:ℤ)),Int.sub_emod 23,p] at a
  norm_num at a
  omega

-- Compare the differentiated polynomial with the even-index indicator.
theorem matching_input {m : ℕ} (odd : m%2=1) (n : ℕ) :
    4 ∣ ((n+1).factorial:ℤ)*coeff (2*m) (n+1)-2*weighted alt n := by
  match n with
  | 0 =>
    rw [absent,show weighted alt 0=0 by decide]
    norm_num
  | 1 =>
    have := odd_second odd
    rw [show weighted alt 1=1 by decide,show ((1+1:ℕ).factorial:ℤ)=2 by rfl]
    change 4 ∣ 2*coeff (2*m) 2-2*1
    omega
  | 2 =>
    rw [Window.Turn.next,show weighted alt 2=0 by decide]
    ring_nf
    omega
  | n+3 =>
    have h : (4:ℤ) ∣ ((n+3+1).factorial:ℤ) := by
      exact_mod_cast dvd_trans (by decide : 4 ∣ (4:ℕ).factorial)
        (Nat.factorial_dvd_factorial (by omega : 4≤n+3+1))
    exact dvd_sub (dvd_mul_of_dvd_left h _) (mul_dvd_mul (dvd_refl (2:ℤ))
      (pay_alt (by omega : 1<n+3)))

def rest (a : ℕ → ℤ) (n : ℕ) :=
  ∑ i∈range n, (n.choose (i+1):ℤ)*a (i+1)*a (n-i)

theorem remove_top (a : ℕ → ℤ) (n : ℕ) :
    weighted a n=rest a n+a 0*a (n+1) := by
  rw [weighted,sum_range_succ']
  simp [rest]

def Agrees (m i : ℕ) := ∃ z : ℤ, jet m i=D m*(alt i+2*z)

theorem congruent {m n : ℕ} (earlier : ∀ i≤n, Agrees m i) :
    2*D m^2 ∣ rest (jet m) n-D m^2*rest alt n := by
  rw [rest,rest,mul_sum,←sum_sub_distrib]
  apply Finset.dvd_sum
  intro i it
  obtain ⟨p,hp⟩ := earlier (i+1) (mem_range.mp it)
  obtain ⟨q,hq⟩ := earlier (n-i) (by omega)
  rw [hp,hq]
  exact ⟨(n.choose (i+1):ℤ)*(alt (i+1)*q+alt (n-i)*p+2*p*q), by ring⟩

theorem scaled_parity {m : ℕ} (odd : m%2=1) (i : ℕ) (le : i≤m) : Agrees m i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => exact ⟨0,by rw [jet_zero];simp [alt]⟩
    | succ n =>
      obtain ⟨p,hp⟩ := matching_input odd n
      obtain ⟨q,hq⟩ := congruent (m:=m) (n:=n) (fun i h => ih i (by omega) (by omega))
      have h := differentiate m n le
      rw [remove_top,jet_zero] at h
      rw [remove_top,show alt 0=1 by rfl] at hp
      refine ⟨p-q, ?_⟩
      apply mul_left_cancel₀ (show 2*D m≠0 from (mul_pos (by decide) (positive_scale m)).ne')
      linear_combination D m^2 * hp - h - 2 * hq

end Window.Scale
