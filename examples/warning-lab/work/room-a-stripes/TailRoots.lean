import RefineDisk

noncomputable section
namespace Stripes.Tree
open Polynomial Finset Window.Settling
open scoped Classical

theorem distinct_pole (x i H : ℕ) (a : x < 2^H) (b : i < 2^H) :
    degree2 (onDisk x H (pole i)) = if i=x then 1 else 0 := by
  by_cases eq : i=x
  · subst i
    rw [pole_term,sub_self,map_zero,zero_add,degree2_scalar,ite_eq_left rfl]
    have unit : Layer X 0 1 := ⟨X,by simp,by simp,by simp⟩
    exact unit.degree
  · have miss : ¬(2:ℤ)^H ∣ (pole i).eval (x:ℤ) := by
      rw [pole,eval_sub,eval_X,eval_C]
      intro dv
      have e : i ≡ x [MOD 2^H] := Nat.modEq_iff_dvd.mpr (by
        rw [Nat.cast_pow,Nat.cast_ofNat];exact dv)
      exact eq (e.eq_of_lt_of_lt b a)
    obtain ⟨_,_,q⟩ := off_path miss
    rw [ite_eq_right eq,q.degree]

/-- At a depth that separates all poles, any specified address gains
    one degree precisely if it occurs among the newly appended indices. -/
theorem final_degree {x H k c : ℕ} (small : x < 2^H) (wide : k < 2^H)
    (start : Ready k x H c) (le : c ≤ k) :
    degree2 (onDisk x H (segment k k)) = degree2 (onDisk x H (segment k c)) +
      (if c < x ∧ x ≤ k then 1 else 0) := by
  have go (n : ℕ) (low : c ≤ n) (high : n ≤ k) :
      Ready k x H n ∧
      degree2 (onDisk x H (segment k n)) = degree2 (onDisk x H (segment k c)) +
        (if c < x ∧ x ≤ n then 1 else 0) := by
    induction n,low using Nat.le_induction with
    | base => exact ⟨start,by rw [ite_eq_right (by omega),add_zero]⟩
    | succ i above ih =>
      obtain ⟨old,eq⟩ := ih (by omega)
      refine ⟨(continue_step old).1,?_⟩
      rw [(continue_step old).2,distinct_pole _ _ _ small (high.trans_lt wide),eq]
      split_ifs <;> omega
  exact (go k le le_rfl).2

theorem to_point {P : ℤ[X]} {x H : ℕ} (deg : degree2 (onDisk x H P) = 1) :
    ∃ z ∈ points P, view H z = view H (x:D) := by
  obtain ⟨y,hit⟩ := linear_root deg
  have nz : P ≠ 0 := by intro bad;simp [bad,onDisk,degree2_zero] at deg
  refine ⟨(x:D)+2^H*y,?_,?_⟩
  · rw [points,Multiset.mem_toFinset,mem_roots (mapped_ne nz),IsRoot]
    rw [onDisk,map_comp,eval_comp] at hit
    simpa [up] using hit
  · rw [map_add,map_mul,map_pow]
    have zero : (view H (2:D))^H = 0 := by
      rw [map_ofNat]
      exact_mod_cast (ZMod.natCast_self (2^H))
    rw [zero,zero_mul,add_zero]

theorem descend_ready {k a d x H c v m : ℕ} (low : d ≤ H)
    (rem : x % 2^d = a) (q : Layer (onDisk x H (segment k c)) v m)
    (budget : v+H ≤ totalCost a d c+c) : Ready k x H c := by
  have cast : a+2^d*(x/2^d) = x := by rw [← rem,Nat.mod_add_div]
  have h := Lift.under_dvd (base_dvd a d c) (x/2^d) (H-d)
  rw [Lift.compose_disk,cast,Nat.add_sub_of_le low] at h
  exact ⟨v,_,by rw [q.degree];exact q,h,budget⟩

theorem descendant {a d x H : ℕ} (P : ℤ[X]) (low : d ≤ H) (rem : x % 2^d = a) :
    onDisk (x/2^d) (H-d) (onDisk a d P) = onDisk x H P := by
  rw [Lift.compose_disk,← rem,Nat.mod_add_div,Nat.add_sub_of_le low]

theorem short_word {x H d : ℕ} (low : d ≤ H) (bound : x < 2^H) : x/2^d < 2^(H-d) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,Nat.sub_add_cancel low]
  exact bound

end Stripes.Tree
