import ThirdColumn
import ShiftError

/- A particular shift can require far fewer readings than the meter.
   For every positive even modulus, a half period is detected by the
   parity of the count left after removing the leading power of two. -/
namespace HalfTurn
open Window.K Window.Warning Window.Periods

def head (k : ℕ) := 2^k.log2
def rest (k : ℕ) := k-head k
def move (m k : ℕ) := period m k/2

theorem top (k : ℕ) (pos : 0<k) : head k≤k ∧ k<2*head k :=
  ⟨(Nat.le_log2 pos.ne').mp le_rfl,by
    have h := Nat.lt_log2_self (n:=k)
    rw [Nat.pow_succ'] at h
    exact h⟩

theorem shape (m : ℕ) (M : 0<m) (E : 2∣m) :
    ∃ b w : ℕ, m=2^(b+1)*w ∧ Odd w := by
  obtain ⟨b,w,H,R⟩ := Nat.exists_eq_two_pow_mul_odd M.ne'
  cases b with
  | zero =>
    rw [pow_zero,one_mul] at R
    rw [R] at E
    exact False.elim ((Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp H)) E)
  | succ b => exact ⟨b,w,R,H⟩

theorem reduce (m k b w : ℕ) (E : m=2^(b+1)*w) (W : Odd w)
    (M : 0<m) (K : 0<k) :
    (∀ n, Agree w k (move m k) n) ∧
    ∃ t, move m k=2^(k.log2+b)+2^(k.log2+(b+1))*t := by
  have P := period_pos M k
  have dv : 2 ∣ period m k := by
    rw [period,ite_eq_right K.ne',E,pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have full : 2*move m k=period m k := Nat.mul_div_cancel' dv
  have J : ∀ n, Agree m k (period m k) n :=
    fun n => (exact_tail ..).mpr (dvd_refl _) n le_rfl
  have A : period w k ∣ period m k := by
    apply (exact_tail _ _ _ 0).mp
    exact fun n _ => Nat.ModEq.of_dvd (show w∣m by rw [E];apply dvd_mul_left) (J n)
  have odd : Nat.Coprime (period w k) 2 := by
    rw [Nat.coprime_two_right,Nat.odd_iff,← Nat.two_dvd_ne_zero]
    intro x
    have h := LastStep.primes (show 0<w by by_contra! z;rw [show w=0 by omega] at E;omega)
      K Nat.prime_two x
    exact (Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp W)) h
  have hidden : ∀ n, Agree w k (move m k) n :=
    fun n => (exact_tail ..).mpr (odd.dvd_of_dvd_mul_left (full.symm ▸ A)) n le_rfl
  refine ⟨hidden,?_⟩
  have cycle := Lift.period_iff k.log2 k b 0 (period m k) (top k K).1 (top k K).2
  have B : 2^(k.log2+(b+1)) ∣ 2*move m k := by
    rw [full]
    exact cycle.mp (fun n _ => Nat.ModEq.of_dvd (show 2^(b+1)∣m by
      rw [E];apply dvd_mul_right) (J n))
  have C : ¬ 2^(k.log2+(b+1)) ∣ move m k := by
    intro g
    have h := (Lift.period_iff k.log2 k b 0 _ (top k K).1 (top k K).2).mpr g
    have paid : period m k ∣ move m k := by
      apply (exact_tail _ _ _ 0).mp
      intro n _
      unfold Agree
      rw [E,← Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_two_left.mpr W).pow_left (b+1))]
      rw [←E]
      exact ⟨h n (by omega),hidden n⟩
    have pos : 0<move m k := by omega
    have := Nat.le_of_dvd pos paid
    omega
  have eq : 2^(k.log2+(b+1))=2*2^(k.log2+b) := by rw [←Nat.add_assoc,Nat.pow_succ']
  rw [eq] at B C
  obtain ⟨s,H⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) B
  have nz : ¬ 2 ∣ s := by
    rintro ⟨z,rfl⟩
    exact C ⟨z,by rw [H];ring⟩
  refine ⟨s/2,?_⟩
  calc
    _ = 2^(k.log2+b)*(1+2*(s/2)) := by rw [show 1+2*(s/2)=s by omega,H]
    _ = _ := by rw [eq];ring

theorem detects (m k n : ℕ) (M : 0<m) (E : 2∣m) (K : 0<k) :
    Agree m k (move m k) n ↔ ways n (rest k)%2=0 := by
  obtain ⟨b,w,h,wOdd⟩ := shape m M E
  obtain ⟨hidden,t,a⟩ := reduce m k b w h wOdd M K
  have cp := (Nat.coprime_two_left.mpr wOdd).pow_left (b+1)
  have shift (x : ℕ) : ways (x+2^(k.log2+(b+1))*t) k%2^(b+1)=ways x k%2^(b+1) :=
    (Lift.period_iff _ _ _ 0 _ (top k K).1 (top k K).2).mpr (dvd_mul_right _ _) x (Nat.zero_le _)
  have pulse := Lift.pulse n k k.log2 b (top k K).2
  rw [Lift.response,ite_eq_left (show 2^k.log2 ≤ k from (top k K).1)] at pulse
  unfold Agree
  conv => lhs; rw [h,←Nat.modEq_and_modEq_iff_modEq_mul cp,←h]
  unfold Agree at hidden
  rw [and_iff_left (hidden n)]
  rw [Nat.ModEq,a,← Nat.add_assoc,shift,pulse]
  change ways n k + 2^b*ways n (rest k) ≡ ways n k [MOD 2^(b+1)] ↔ _
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    pow_succ,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _),Nat.dvd_iff_mod_eq_zero]

theorem longest (m k t : ℕ) (M : 0<m) (E : 2 ∣ m) (K : 0<k) :
    (∃ n, Run m k (move m k) n t) ↔ t ≤ rest k := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨i,l,w⟩ := ShiftError.odd_within n (rest k)
    by_contra! u
    have := (detects m k (n+i) M E K).mp (h i (by omega))
    omega
  · intro l
    refine ⟨1,fun i hi => (detects m k _ M E K).mpr ?_⟩
    rw [saturated _ _ (by omega)]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : 1≤1+i))

theorem seventeen (m n : ℕ) (M : 0<m) (E : 2∣m) :
    Agree m 17 (move m 17) n ↔ n%2=1 := by
  rw [detects m 17 n M E (by decide),show rest 17=1 by decide,one_count]
  omega

end HalfTurn
