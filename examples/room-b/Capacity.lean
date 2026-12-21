import Binary
import Window

/- The same integer update runs from the empty record, without a
   reset. The budget alone determines when it runs out of live rows.
   Here we check when that output also serves the observation job. -/
noncomputable section
namespace Capacity
open Half Flow Earned Units Report TwoEnds Endpoints Stationary
variable {w v : Pattern.Rates} {D b N t : ℕ}

theorem unit_end (p : 0<D) :
    book D (D.log2+1) (D.log2+1)=1 := by
  rw [Half.diagonal,Binary.leading p]
  rfl

theorem no_old (p : 0<D) (empty : book D (D.log2+1) 0=0) :
    D = 2^D.log2 := by
  let w := IntegerLaw.rates D
  let t := D.log2
  have h (i) (le : i≤t) : w (t+1) i=0 := by
    have z := Binary.partial_sum p le (Nat.lt_succ_self D.log2)
    rw [empty] at z
    have eq : book D (D.log2+1) i=0 := Nat.eq_zero_of_le_zero ((Nat.le_add_right _ _).trans_eq z)
    simp [w,t,IntegerLaw.rates,eq]
  have old : FollowUp.held w t (t+1)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Settlement.observe,h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),mul_zero]
  have g := TwoEnds.total (IntegerLaw.law p) t
  have z : D*w (t+1) (t+1)=1 := by
    unfold w
    rw [IntegerLaw.cases p,Nat.cast_eq_one]
    exact unit_end p
  change FollowUp.held w t (t+1) + (2:ℝ)^t * w (t+1) (t+1) = 1 at g
  rw [old,zero_add] at g
  have eq : (D:ℝ)=(2:ℝ)^t := by
    have e := congrArg ((D:ℝ) * ·) g
    rwa [mul_left_comm,z,mul_one,mul_one,eq_comm] at e
  exact_mod_cast eq

theorem open_row (p : 0<D) (le : t≤D.log2) (r : ℕ) (h : r≤t) :
    0 < IntegerLaw.rates D t r := by
  rw [IntegerLaw.positive p]
  have power := (Nat.le_log2 p.ne').mp le
  have m := Half.lower (book D t) t r h
  rw [remaining] at m
  exact (Nat.div_pos power (Nat.two_pow_pos _)).trans_le m

theorem serves (p : 0<D) :
    accepts (IntegerLaw.rates D) b N D ↔ 2^(N+b+2)<D := by
  refine ⟨fun h => Earned.lower h,?_⟩
  intro more
  let t := N+b+2
  have l := (Nat.le_log2 p.ne').mpr more.le
  change t≤D.log2 at l
  apply Report.bridge.mpr
  refine ⟨IntegerLaw.law p,IntegerLaw.counted_all p _,?_,(IntegerLaw.fires p t).mpr more.le⟩
  rcases eq_or_lt_of_le l with e|lt
  · change 0 < IntegerLaw.rates D (t+1) 0
    rw [IntegerLaw.positive p,e]
    by_contra! z
    have eq := no_old p (Nat.eq_zero_of_le_zero z)
    change 2^t < D at more
    rw [e] at more
    exact more.ne' eq
  exact open_row p lt 0 (Nat.zero_le _)

theorem window (p : 0<D) :
    accepts (IntegerLaw.rates D) b N D ∧ stops (IntegerLaw.rates D) (N+b+3) ↔
    2^(N+b+2) < D ∧ D < 2^(N+b+3) := by
  rw [serves p,IntegerLaw.band p]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.le,h.2⟩⟩

theorem cheapest (b N : ℕ) :
    optimal (IntegerLaw.rates (2^(N+b+2)+1)) b N (2^(N+b+2)+1) :=
  ⟨(serves (by positivity)).mpr (Nat.lt_succ_self _),fun _ _ h => Earned.lower h⟩

theorem agrees (a : optimal w b N D) (g : optimal v b N D) :
    sameTable w v := by
  let t := N+b+2
  have e : present w t (capacity t) := ends a
  have h : present v t (capacity t) := ends g
  have old (n : ℕ) (l : n≤t) (r : ℕ) (q : r≤n) : w n r=v n r := by
    rw [snapshot e l q,snapshot h l q]
  have final (r : ℕ) (q : r≤t+1) : w (t+1) r=v (t+1) r := by
    rcases eq_or_lt_of_le q with eq|lt
    · subst r
      have u := Copies.final_unit a
      have z := Copies.final_unit g
      have dp := (bridge.mp a.1).2.1.1
      exact mul_left_cancel₀ (by positivity : (D:ℝ)≠0) (u.trans z.symm)
    rw [at_first e (Nat.le_of_lt_succ lt),at_first h (Nat.le_of_lt_succ lt)]
  intro n r q
  rcases le_or_gt n t with l|l
  · exact old n l r q
  by_cases pr : r≤t+1
  · rw [forever e (by unfold t;omega) l r pr,forever h (by unfold t;omega) l r pr]
    exact final r pr
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  have ww := Moving.decreases e.1 (le_refl _) q
  have vv := Moving.decreases h.1 (le_refl _) q
  have u := no_new e (by unfold t;omega) (show t+1≤s by omega)
  have z := no_new h (by unfold t;omega) (show t+1≤s by omega)
  linarith only [ww,vv,u,z,e.1.nonneg n _ q,h.1.nonneg n _ q]

theorem implementation (a : optimal w b N D) :
    sameTable w (IntegerLaw.rates D) := by
  apply agrees a
  rw [exact_cost a]
  exact cheapest b N

end Capacity
