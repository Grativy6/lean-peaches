import LargeFactor
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {k x y J M n d A : ℕ}

theorem decode_bound {s : Finset ℕ} {f : ℕ → ℕ} (le : ∀ i∈s, f i≤A)
    (inj : ∀ i∈s, ∀ j∈s, f i=f j → i=j) : s.card≤A+1 := by
  rw [←card_range (A+1)]
  exact card_le_card_of_injOn f (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le i hi)))
    (fun i hi j hj => inj i hi j hj)

theorem same_strip {r : ℕ} (u : x≡r [MOD d]) (v : y≡r [MOD d])
    (same : x/d=y/d) : x=y := by
  have eq : x%d=y%d := u.trans v.symm
  exact (Nat.mod_add_div x d).symm.trans (by rw [eq,same,Nat.mod_add_div])

theorem strips {s : Finset ℕ} {r : ℕ}
    (small : ∀ j∈s, j≤J) (same : ∀ j∈s, j≡r [MOD d]) :
    s.card≤J/d+1 :=
  decode_bound (f:=fun i => i/d) (fun i hi => Nat.div_le_div_right (small i hi))
    (fun i hi j hj => same_strip (same i hi) (same j hj))

theorem quotient_sum (x L : ℕ) :
    ∑ j ∈ Ico 1 (2^L), x/j ≤ L*x := by
  induction L with
  | zero => simp
  | succ L ih =>
    have lo := Nat.two_pow_pos L
    have hi : 2^L≤(2:ℕ)^(L+1) := by rw [pow_succ];omega
    rw [←sum_Ico_consecutive (fun j : ℕ => x/j) (by omega : 1≤2^L) hi,add_mul,one_mul]
    refine Nat.add_le_add ih ?_
    calc
      _ ≤ ∑ _ ∈ Ico (2^L) (2^(L+1)), x/2^L :=
        sum_le_sum fun j hj => Nat.div_le_div_left (mem_Ico.mp hj).1 lo
      _ = 2^L*(x/2^L) := by
        rw [sum_const,Nat.card_Ico,smul_eq_mul,pow_succ,show 2^L*2-2^L=2^L by omega]
      _ ≤ x := Nat.mul_div_le _ _

theorem harmonic {L : ℕ} (small : J<2^L) (x : ℕ) :
    ∑ j ∈ Icc 1 J, x/j ≤ L*x := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => Nat.zero_le _))
    (quotient_sum x L)
  exact fun i hi => mem_Ico.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans_lt small⟩

end Window.FactorGap
