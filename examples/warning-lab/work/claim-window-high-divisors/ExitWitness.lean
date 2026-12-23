import OneChoice
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {u r x j k n : ℕ}

-- A single evaluation at x verifies the first failing step. The previous
-- representative is recovered by reducing x modulo the preceding width.
def StopProof (u r i x : ℕ) :=
    i+1≤threshold u r ∧ ClassOne u r x ∧ reads u r x (i+1) ∧
    x<2^(start u r+(i+1)) ∧
    Nat.lcmUpto (allowance u r) < 2^u*x ∧
    2^u*(x%2^(start u r+i))≤Nat.lcmUpto (allowance u r)

instance (u r i x : ℕ) : Decidable (StopProof u r i x) := by
  unfold StopProof ClassOne
  infer_instance

theorem StopProof.first (h : Lane u r) (c : StopProof u r j x) :
    climb u r (j+1)=x ∧ Exit u r (j+1) := by
  obtain ⟨_,a,v,b,m,n⟩ := c
  have hit := h.fast a ((reads_iff ..).mp v) b
  refine ⟨hit,(h.first_iff j).mpr ⟨?_,?_⟩⟩
  · rw [fits,h.keeps (Nat.le_succ j),hit];exact n
  · rw [fits,hit];exact m.not_ge

theorem StopProof.drops (h : Lane u r) (c : StopProof u r j x) {y : ℕ} (a : Later u r y) :
    False :=
  (c.first h).2.1 (a.stays h c.1)

def Sealed (k : ℕ) := ∀ n, ¬UpperTest k n

theorem seal_with (big : 9≤k) (odd : Odd k) (ne : k≠11)
    (c : StopProof k.log2 (tail k) j x) : Sealed k := by
  intro n a
  obtain ⟨_,_,b⟩ := unpack a (identify big odd).2.2.2
  exact c.drops (normal_lane big odd ne) b

theorem lower_after (big : 9≤k) (under : k<524287) (odd : Odd k) (s : Sealed k)
    (hit : Extra n k) (later : n≠2*k+1) : (n+1).trailingZeros<k.log2 := by
  have d := no_exception_below (by omega) under odd hit later
  have pos := true_depth (Nat.succ_pos n)
  have dv := dvd_trans pos.1 d
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _),
    Nat.factorization_lcmUpto _ Nat.prime_two] at dv
  have v := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : k≠0)).mp dv
  have le := (Nat.le_log2 (by omega : k≠0)).mpr v
  exact le.lt_of_ne fun eq => s n (high_hit (by omega) odd hit later (eq ▸ pos))

theorem half_lcm (big : 9≤k) (under : k<524287) (odd : Odd k) (s : Sealed k)
    (hit : Extra n k) (later : n≠2*k+1) : n+1 ∣ Nat.lcmUpto k/2 := by
  have dv := no_exception_below (by omega) under odd hit later
  have h := lower_after big under odd s hit later
  obtain ⟨x,e⟩ := dv
  have d : 2^k.log2∣Nat.lcmUpto k := Finset.dvd_lcm (s:=Icc 1 k)
    (f:=id) (b:=2^k.log2) (mem_Icc.mpr ⟨Nat.two_pow_pos _,Nat.log2_self_le (by omega)⟩)
  rw [e] at d
  have even : Even x := by
    by_contra bad
    have cop := (Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp bad)).pow_left k.log2
    have u := cop.dvd_of_dvd_mul_right d
    exact (true_depth (Nat.succ_pos n)).2 (dvd_trans (Nat.pow_dvd_pow _ h) u)
  obtain ⟨i,I⟩ := even
  rw [e,I,mul_add,←mul_two,Nat.mul_div_cancel _ (by decide : 0<2)]
  exact dvd_mul_right _ _

end Window.High
