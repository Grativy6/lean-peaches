import MomentOrders
import Mathlib.Algebra.Polynomial.Div

/- Finite interpolation for a sequence of different cutoffs. The
   polynomial may change after a point is selected. It suffices that
   all larger cuts satisfy the required inequality at that point. -/
noncomputable section
namespace Stripes.Fixed
open Center Polynomial Finset
open scoped Classical

variable {n h : ℕ} {S : Finset ℕ} {p : ℚ[X]} {x y : ℚ}

def reads (p : ℚ[X]) (n h : ℕ) := ∃ x : ℚ, Exact x h ∧ High (p.eval x) (n*(h:ℤ))

theorem remove_point (top : p.natDegree ≤ n+1) (x : ℚ) :
    ∃ q : ℚ[X], q.natDegree ≤ n ∧ q.coeff n=p.coeff (n+1) ∧
      ∀ y : ℚ, (y-x)*q.eval y=p.eval y-p.eval x := by
  let q := p /ₘ (X-C x)
  have small : q.natDegree ≤ n := by
    rw [show q=p /ₘ (X-C x) from rfl,natDegree_divByMonic _ (monic_X_sub_C _),
      natDegree_X_sub_C]
    omega
  have eq : C (p.eval x)+q*(X-C x)=p := by
    rw [← modByMonic_X_sub_C_eq_C_eval,mul_comm q]
    exact modByMonic_add_div _ _
  refine ⟨q,small,?_,?_⟩
  · conv_rhs => rw [← eq]
    rw [coeff_add,coeff_C,ite_eq_right (by omega),zero_add,coeff_mul_X_sub_C,
      coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n+1),zero_mul,sub_zero]
  intro y
  have step := congrArg (Polynomial.eval y) eq
  rw [eval_add,eval_C,eval_mul,eval_sub,eval_X,eval_C] at step
  linear_combination step

theorem descent {q : ℚ[X]} {b : ℕ} (values : ∀ t : ℚ, (t-x)*q.eval t=p.eval t-p.eval x)
    (first : Exact x b) (hit : High (p.eval x) (↑(n+1:ℕ)*b))
    (lo : h < b) (second : reads p (n+1) h) : reads q n h := by
  obtain ⟨y,e,good⟩ := second
  have price : Exact (y-x) h := by
    rw [sub_eq_add_neg]
    exact e.add (first.high.neg.of_le (by omega))
  have high := hit.of_le (mul_le_mul_of_nonneg_left
    (by omega : (h:ℤ) ≤ b) (show (0:ℤ) ≤ ↑(n+1:ℕ) by positivity))
  have difference := good.sub high
  rw [← values y,Moments.mul_scale price,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
    add_sub_cancel_right] at difference
  exact ⟨y,e,difference⟩

theorem top_integral (top : p.natDegree ≤ n) (many : n < S.card)
    (all : ∀ h ∈ S, reads p n h) : High (p.coeff n) 0 := by
  induction n generalizing p S with
  | zero =>
    obtain ⟨h,mem⟩ := card_pos.mp many
    obtain ⟨x,_,read⟩ := all h mem
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero top)
    conv at read => lhs;rw [eq,eval_C]
    simpa using read
  | succ n ih =>
    have live : S.Nonempty := card_pos.mp (by omega)
    let b := S.max' live
    obtain ⟨x,price,hit⟩ := all b (max'_mem _ _)
    obtain ⟨q,small,same,values⟩ := remove_point top x
    rw [← same]
    apply ih (S:=S.erase b) small
    · rw [card_erase_of_mem (show b ∈ S from max'_mem _ _)];omega
    intro h mem
    obtain ⟨ne,inside⟩ := mem_erase.mp mem
    have bound : h ≤ b := le_max' _ _ inside
    exact descent values price hit (by omega) (all h inside)

def frequent (P : ℕ → ℚ[X]) (n : ℕ) :=
  ∀ t : ℕ, ∃ h ≥ t, ∃ cut, ∀ k ≥ cut, reads (P k) n h

theorem select_many {P : ℕ → ℚ[X]} (often : frequent P n) (count : ℕ) :
    ∃ S : Finset ℕ, S.card=count ∧ ∃ cut, ∀ k ≥ cut, ∀ h ∈ S, reads (P k) n h := by
  induction count with
  | zero => exact ⟨∅,rfl,0,by simp⟩
  | succ m ih =>
    obtain ⟨T,size,B,ok⟩ := ih
    obtain ⟨h,large,C,last⟩ := often (T.sup id+1)
    have fresh : h∉T := fun ht => by
      have bound : h ≤ T.sup id := le_sup (f:=id) ht
      omega
    refine ⟨insert h T,by rw [card_insert_of_notMem fresh,size],max B C,?_⟩
    intro k big i mem
    rcases mem_insert.mp mem with rfl|past
    · exact last k (by omega)
    exact ok k (by omega) i past

theorem finite_cuts {P : ℕ → ℚ[X]} {B : ℕ} (low : ∀ k, (P k).natDegree ≤ n)
    (fails : ∀ k ≥ B, ¬High ((P k).coeff n) 0) : ¬frequent P n := by
  intro often
  obtain ⟨T,size,C,ok⟩ := select_many often (n+1)
  exact fails (max B C) (by omega) (top_integral (low _) (by omega : n < T.card)
    (ok _ (by omega)))

end Stripes.Fixed
