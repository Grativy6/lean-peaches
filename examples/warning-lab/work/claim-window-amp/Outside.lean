import Span
import AfterHalfway
import Clocks

namespace Window.Amp
open Window.K Window.Warning Window.Center Window.Delay

theorem one_more_run (k n : ℕ) (late : 2*k+1<n) :
    ways n k < 2^(n-1) := by
  let j := n-(k+1)
  have gt : k<j := by unfold j;omega
  have step : ways n k<ways n (k+1) := by
    rw [bump]
    have := Nat.choose_pos (show k+1≤n by omega)
    omega
  have up (i : ℕ) (l : k+1 ≤ i) : ways n k < ways n i := by
    induction i,l using Nat.le_induction with
    | base => exact step
    | succ i _ ih => rw [increment];omega
  have h := complementary k j
  rw [show k+j+1=n by unfold j;omega] at h
  have e : 2^n=2^(n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  have := up _ gt
  omega

theorem price_range {n k b : ℕ} (hk : 0<k) (late : 2*k+1<n) (eq : ways n k=2^b) :
    2*k < b ∧ b<n-1 := by
  have h := one_more_run k n late
  rw [eq] at h
  exact ⟨high_power hk late eq,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h⟩

theorem price_fixed {n k b : ℕ} (hk : 0<k) (late : 2*k+1<n) (eq : ways n k=2^b) :
    b=exponent k n := by
  have far := (after_halfway k n hk ((power_iff _ _).mpr ⟨by omega,b,eq⟩)).resolve_left
    (by omega)
  apply located hk (by omega : 3*k≤n+1)
  rw [←eq]
  exact true_near n k hk (by omega)

def target (k n : ℕ) := 2^exponent k n
def Clears (k n a : ℕ) := Near k n (target k n) ∧ Agrees k n (target k n) a
instance (k n a : ℕ) : Decidable (Clears k n a) := by unfold Clears;infer_instance

theorem target_right {k n : ℕ} (hk : 0<k) (late : 2*k+1<n) (h : Extra n k) :
    ways n k=target k n := by
  obtain ⟨_,b,e⟩ := (power_iff _ _).mp h
  rw [target,←price_fixed hk late e,e]

theorem outside_iff {n k : ℕ} (hk : 0<k) (far : 3*k<n) :
    Extra n k ↔ Clears k n (2*k) := by
  rw [Clears,decode hk far]
  exact ⟨fun h => (target_right hk (by omega) h).symm,
    fun eq => (power_iff _ _).mpr ⟨by omega,exponent k n,eq.symm⟩⟩

def accepted (k n : ℕ) : Bool :=
  if k=0 then decide (0<n)
  else if n≤3*(k+1) then decide (n=2*k+1)
  else decide (Clears k n (2*k))

theorem accepted_iff (k n : ℕ) : accepted k n=true ↔ Extra n k := by
  unfold accepted
  split
  · subst k;rw [zero_iff,decide_eq_true_eq]
  split
  · rename_i low
    rw [decide_eq_true_eq,Window.Center.band_iff k n (by omega) low]
  · rw [decide_eq_true_eq,outside_iff (by omega : 0<k) (by omega : 3*k<n)]

theorem binomial (k n : ℕ) : accepted k n=true ↔
    k<n ∧ ∃ b : ℕ, (∑ i ∈ Finset.range (k+1), n.choose i)=2^b := by
  rw [accepted_iff,power_iff,standard_count]

end Window.Amp
