import RepeatBlock

noncomputable section
namespace Stripes.Slide
open Finset Filter Topology
open scoped Classical

variable {s : Finset ℕ} {m n N : ℕ}

def missed (s : Finset ℕ) (N : ℕ) := bad s 0 N

theorem longer (s : Finset ℕ) (le : m ≤ n) : (missed s m).card ≤ (missed s n).card := by
  apply card_le_card
  intro i hi
  obtain ⟨mem,diff⟩ := mem_filter.mp hi
  rw [mem_Ico] at mem
  exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),diff⟩

theorem append (s : Finset ℕ) (m n : ℕ) :
    (missed s (m+n)).card ≤ (missed s m).card + (bad s m n).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro i hi
  obtain ⟨mem,fail⟩ := mem_filter.mp hi
  rw [mem_Ico] at mem
  apply mem_union.mpr
  rcases lt_or_ge i m with l|r
  · exact Or.inl (mem_filter.mpr ⟨mem_Ico.mpr (by omega),fail⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_Ico.mpr (by omega),fail⟩)

/-- Three consecutive pieces of length m cover the doubling from
    3m to 6m, and each can lose at most the same fixed number. -/
theorem double (enough : ∀ j ≥ 3*m, (changes s j).card ≤ cost s) :
    (missed s (3*(2*m))).card ≤ (missed s (3*m)).card+3*cost s := by
  have a := (append s (3*m) m).trans
    (Nat.add_le_add_left (block_cost (enough _ le_rfl) (by omega : m ≤ (3*m)/3+1)) _)
  have b := (append s (3*m+m) m).trans
    (Nat.add_le_add_left (block_cost (enough _ (by omega)) (by omega : m ≤ (3*m+m)/3+1)) _)
  have c := (append s (3*m+m+m) m).trans
    (Nat.add_le_add_left (block_cost (enough _ (by omega)) (by omega : m ≤ (3*m+m+m)/3+1)) _)
  rw [show 3*(2*m)=3*m+m+m+m by omega]
  omega

theorem logarithmic (s : Finset ℕ) :
    ∃ C : ℕ, ∀ N, (missed s N).card ≤ C+Density.bits N*(3*cost s) := by
  obtain ⟨a,ok⟩ := eventually_atTop.mp (multiplier_law s)
  let d := a+1
  let C := (missed s (3*d)).card
  have size (j : ℕ) : (missed s (3*(2^j*d))).card ≤ C+j*(3*cost s) := by
    induction j with
    | zero => simp [C]
    | succ j ih =>
      have big : d ≤ 2^j*d := Nat.le_mul_of_pos_left d (Nat.two_pow_pos _)
      have step := double (s:=s) (m:=2^j*d) (fun i lo => ok i (by unfold d at *;omega))
      rw [pow_succ',mul_assoc 2 (2^j),Nat.succ_mul j]
      omega
  refine ⟨C,fun N => (longer s ?_).trans (size (Density.bits N))⟩
  have ge := Nat.le_mul_of_pos_right (2^Density.bits N) (show 0 < d by unfold d;omega)
  have : N < 2^Density.bits N := Nat.lt_log2_self
  omega

/-- The exceptional powers have density zero in the exponent. -/
theorem exception_limit (s : Finset ℕ) :
    Tendsto (fun N : ℕ => ((missed s N).card:ℝ)/N) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := logarithmic s
  have right : Tendsto (fun N : ℕ => (C:ℝ)/N+((Density.bits N:ℝ)/N)*(3*(cost s:ℝ)))
      atTop (𝓝 0) := by
    have first : Tendsto (fun N : ℕ => (C:ℝ)/N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using first.add ((Density.power_over_input 1).mul_const (3*(cost s:ℝ)))
  apply squeeze_zero (fun N => by positivity) _ right
  intro N
  rw [div_mul_eq_mul_div,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h N) (by positivity)

def copies (s : Finset ℕ) (N : ℕ) :=
  (range N).filter (fun r => Repeats s (2^r))

theorem density_one (s : Finset ℕ) :
    Tendsto (fun N : ℕ => ((copies s N).card:ℝ)/N) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => 1-((missed s N).card:ℝ)/N) atTop (𝓝 1) := by
    simpa using (exception_limit s).const_sub 1
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N pos
  have both : (copies s N).card + (missed s N).card=N := by
    have rangeEq : Ico 0 (0+N) = range N := by ext; simp
    rw [copies,missed,bad,rangeEq,card_filter_add_card_filter_not,card_range]
  have eq : (1:ℝ)=N/(N:ℝ) := (div_self (by positivity : (N:ℝ) ≠ 0)).symm
  rw [eq,← sub_div,sub_eq_iff_eq_add.mpr (by exact_mod_cast both.symm :
    (N:ℝ)=((copies s N).card:ℝ)+(missed s N).card)]

end Stripes.Slide
