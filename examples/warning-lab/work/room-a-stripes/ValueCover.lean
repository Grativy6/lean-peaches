import OrderSplit
import LinearDisk

noncomputable section
namespace Stripes.Frequency
open Polynomial Finset Density
open scoped Classical

def occupied (P : ℤ[X]) (s : ℕ) :=
  (range (2^s)).filter (fun a => 0 < degree2 (onDisk a s P))

theorem total_degree (P : ℤ[X]) (s : ℕ) :
    (∑ a ∈ range (2^s), degree2 (onDisk a s P)) ≤ degree2 P := by
  induction s with
  | zero => simp [onDisk]
  | succ s ih =>
    rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib]
    apply le_trans _ ih
    apply sum_le_sum
    intro a _
    rw [add_comm (2^s) a]
    exact Stripes.split _ _ _

theorem occupied_le (P : ℤ[X]) (s : ℕ) : (occupied P s).card ≤ degree2 P := by
  rw [occupied,card_filter]
  apply le_trans _ (total_degree P s)
  apply sum_le_sum
  intro a _
  split <;> omega

theorem content_bound {P : ℤ[X]} {u m : ℕ} (layer : Layer P u m) (s : ℕ) {a : ℕ}
    (low : a < 2^s) :
    ∃ v j, Layer (onDisk a s P) v j ∧ v ≤ u + s*m ∧ j ≤ m := by
  induction s generalizing a with
  | zero =>
    rw [pow_zero] at low
    exact ⟨u,m,by simpa [onDisk,show a=0 by omega] using layer,by simp,le_rfl⟩
  | succ s ih =>
    rw [pow_succ] at low
    let b := a%2^s
    have lt : b < 2^s := Nat.mod_lt _ (Nat.two_pow_pos _)
    obtain ⟨v,j,g,cost,cap⟩ := ih lt
    obtain ⟨h,l⟩ := degree2_spec (disk_nonzero g.nonzero 0 1)
    obtain ⟨t,r⟩ := degree2_spec (disk_nonzero g.nonzero 1 1)
    have bill := step_bound g l r
    have sum := split_step (onDisk b s P)
    rw [g.degree] at sum
    rw [Nat.succ_mul]
    by_cases before : a < 2^s
    · have z : b=a := Nat.mod_eq_of_lt before
      refine ⟨h,degree2 (onDisk 0 1 (onDisk b s P)),?_,by omega,by omega⟩
      convert l using 1
      rw [nesting,mul_zero,add_zero,z]
    · have z : b+2^s=a := by
        unfold b
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨t,degree2 (onDisk 1 1 (onDisk b s P)),?_,by omega,by omega⟩
      convert r using 1
      rw [nesting,mul_one,z]

theorem unit_eval {P : ℤ[X]} {u : ℕ} (layer : Layer P u 0) (n : ℕ) :
    OrderTwo u (P.eval (n:ℤ)) := by
  obtain ⟨R,eq,nz,d⟩ := layer
  rw [eq,eval_mul,eval_C]
  apply OrderTwo.scaled
  rw [← red_zero,← eval_map_apply,eq_C_of_natDegree_eq_zero d,eval_C]
  have c := leading_unit nz d
  rw [coeff_map,red_zero]
  exact c

/-- Uniform cover of all large values of an integral polynomial.
    The threshold is independent of the input size. -/
theorem cover {P : ℤ[X]} {u m s M : ℕ} (layer : Layer P u m)
    (room : u+s*m < M) :
    ∃ S : Finset ℕ, S.card ≤ m ∧ ∀ n : ℕ, (2:ℤ)^M ∣ P.eval (n:ℤ) → n%2^s ∈ S := by
  refine ⟨occupied P s,(occupied_le _ _).trans layer.degree.le,?_⟩
  intro n high
  have lt := Nat.mod_lt n (Nat.two_pow_pos s)
  refine mem_filter.mpr ⟨mem_range.mpr lt,?_⟩
  obtain ⟨v,j,g,cost,_⟩ := content_bound layer s lt
  rw [g.degree]
  by_contra! small
  have atWord := unit_eval (show Layer (onDisk (n%2^s) s P) v 0 by
    rwa [Nat.eq_zero_of_le_zero small] at g) (n/2^s)
  rw [onDisk,eval_comp,eval_add,eval_C,eval_mul,eval_C,eval_X,
    show ((n%2^s:ℕ):ℤ)+2^s*((n/2^s:ℕ):ℤ)=(n:ℤ) by
      exact_mod_cast Nat.mod_add_div n (2^s)] at atWord
  have := atWord.le high
  omega

end Stripes.Frequency
