import OnePair

noncomputable section
namespace Stripes.Frequency
open Window.Roots Window.Settling Density Stripes.Phase Finset

/-- Sufficient input to the last induction. This is an explicit
    hypothesis in the Lean version of the existence claim. -/
def CanIsolate : Prop :=
  ∀ b M n : ℕ, 0 < b → 0 < M → ∃ k s c D e a d : ℕ,
    n < k ∧ k ≡ b [MOD M] ∧ Scale b s c D e ∧ k%2^e=b ∧
    D ≤ d ∧ Seed k a d ∧ symbol k (a+2^d) (d+1)=1 ∧
    Alone k a s D (horizon k)

theorem add_pair (h : CanIsolate) {b M : ℕ} (n : ℕ) (pos : 0 < b) (modulus : 0 < M) :
    ∃ k, n < k ∧ k ≡ b [MOD M] ∧ k-(places k).card=b-(places b).card+2 := by
  obtain ⟨k,_,_,_,_,_,_,lt,rem,params,bits,late,hit,paid,alone⟩ := h b M n pos modulus
  exact ⟨k,lt,rem,exact_plus_two params bits late hit paid alone⟩

theorem pair_progression (h : CanIsolate) {b M : ℕ} (n m : ℕ) (pos : 0 < b)
    (modulus : 0 < M) :
    ∃ k, n < k ∧ k ≡ b [MOD M] ∧ k-(places k).card=b-(places b).card+2*(m+1) := by
  induction m with
  | zero => simpa using add_pair h n pos modulus
  | succ m ih =>
    obtain ⟨k,lt,rem,card⟩ := ih
    obtain ⟨l,large,cong,eq⟩ := add_pair h n (show 0 < k by omega) modulus
    exact ⟨l,large,cong.trans rem,by omega⟩

theorem even_if_isolated (h : CanIsolate) (m : ℕ) :
    ∃ k, k-(places k).card=2*m := by
  have full : (places 1).card=1 := by
    have deg := (Parity.monic_degree (cleared_degree 1).1).trans (cleared_degree 1).2
    exact (Parity.exact_at_one deg.le).trans deg
  cases m with
  | zero => exact ⟨1,by rw [full]⟩
  | succ m =>
    obtain ⟨k,_,_,eq⟩ := pair_progression h 0 m (by decide : 0 < 1) (by decide : 0 < 1)
    exact ⟨k,by omega⟩

/-- Ordinary size of the first-order motion of the pole at i. -/
def shiftRatio (b i : ℕ) : ℚ := (2:ℚ)^i / Window.K.ways i b

theorem shift_positive (b i : ℕ) : 0 < shiftRatio b i :=
  div_pos (by positivity) (by exact_mod_cast Window.K.positive i b)

theorem ratio_step {b i : ℕ} (le : b ≤ i) :
    shiftRatio b i < shiftRatio b (i+1) := by
  have grow : Window.K.ways (i+1) b < 2*Window.K.ways i b := by
    cases b with
    | zero => simp [Window.K.zero_limit]
    | succ b =>
      have add : Window.K.ways (i+1) (b+1)=Window.K.ways i (b+1)+Window.K.ways i b := rfl
      rw [add,Lift.extra i b]
      have := Nat.choose_pos le
      omega
  have hi : (Window.K.ways (i+1) b:ℚ)<2*Window.K.ways i b := by exact_mod_cast grow
  rw [shiftRatio,shiftRatio,div_lt_div_iff₀ (by exact_mod_cast Window.K.positive i b)
    (by exact_mod_cast Window.K.positive (i+1) b),pow_succ,mul_assoc]
  exact mul_lt_mul_of_pos_left hi (by positivity)

theorem ratio_strict {b i j : ℕ} (le : b ≤ j) (later : j < i) :
    shiftRatio b j < shiftRatio b i := by
  induction i,later using Nat.le_induction with
  | base => exact ratio_step le
  | succ n big ih => exact ih.trans (ratio_step (by omega))

/-- The explicit quadratic coefficient after simplifying the derivative sums. -/
def bend (j : ℕ) : ℚ :=
  (∑ u ∈ Ico 1 j, (1/(2:ℚ)^u-1/(2:ℚ)^j)/u)/2^j

theorem bend_positive {j : ℕ} (more : 1 < j) : 0 < bend j := by
  apply div_pos _ (by positivity)
  apply sum_pos _ ⟨1,mem_Ico.mpr ⟨le_rfl,more⟩⟩
  intro i hi
  obtain ⟨lo,lt⟩ := mem_Ico.mp hi
  exact div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity)
    (pow_lt_pow_right₀ (by norm_num) lt))) (by exact_mod_cast (show 0 < i from lo))

end Stripes.Frequency
