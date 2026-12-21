import Report

/- The budget is minimized over both populations and report times.
   Avoid putting the computed horizon in the definition of optimality. -/
noncomputable section
namespace Earned
open Pattern Flow Settlement Moving Units Report TwoEnds Endpoints
variable {w v : Rates} {b N K D : ℕ}

def stops (w : Rates) (K : ℕ) :=
  0 < K ∧ 0 < w K K ∧ ∀ n, K ≤ n → w (n+1) (n+1) = 0

def optimal (w : Rates) (b N D : ℕ) :=
  accepts w b N D ∧ ∀ v E, accepts v b N E → D ≤ E

theorem lower (h : accepts w b N D) : 2^(N+b+2)+1 ≤ D :=
  TwoEnds.minimum (bridge.mp h)

theorem attained (b N : ℕ) : ∃ w, optimal w b N (2^(N+b+2)+1) := by
  obtain ⟨w,h⟩ := TwoEnds.sharp (N+b+2)
  exact ⟨w,bridge.mpr h,fun _ _ a => lower a⟩

theorem exact_cost (h : optimal w b N D) : D=2^(N+b+2)+1 := by
  obtain ⟨v,g⟩ := attained b N
  exact le_antisymm (h.2 _ _ g.1) (lower h.1)

theorem ends (h : optimal w b N D) :
    present w (N+b+2) (capacity (N+b+2)) := by
  have t := bridge.mp h.1
  rw [exact_cost h] at t
  exact t

theorem final_change (h : optimal w b N D) : stops w (N+b+3) :=
  ⟨by omega,(ends h).2.2.2,fun _ le => no_new (ends h) (by omega) le⟩

theorem only_one {i j : ℕ} (a : stops w i) (b : stops w j) : i = j := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.1.ne'
    exact b.2.1.ne' (a.2.2 k (by omega))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.1.ne'
  exact a.2.1.ne' (b.2.2 k (by omega))

theorem last_iff (h : optimal w b N D) : stops w K ↔ K=N+b+3 :=
  ⟨fun s => only_one s (final_change h),fun e => e.symm ▸ final_change h⟩

theorem quiet_share (h : optimal w b N D) (le : N+b+3 ≤ K) :
    w K 0 = 1 / D := by
  rw [remains (ends h) (by omega) le,amount,capacity,exact_cost h]

theorem copies (h : optimal w b N D) (r : ℕ) (hr : r≤N) :
    (D:ℝ)*w N r = 2^(b+2)+(if r=0 then 1 else 0) := by
  have p := earlier_plan (ends h) (N:=N) (by omega) hr
  rw [show N+b+2-N=b+2 by omega] at p
  have e : D = Single.population N (2^(b+2)) := by
    rw [exact_cost h,Single.population,← pow_add,add_assoc N b]
  rw [e,p,Single.cases_at _ _ _ _ (Nat.zero_le N) rfl]
  norm_cast

theorem original (h : optimal w 0 N D) :
    D=4*2^N+1 ∧ stops w (N+3) ∧
    ∀ r, r≤N → (D:ℝ)*w N r = if r=0 then 5 else 4 := by
  refine ⟨?_,final_change h,fun r hr => ?_⟩
  · rw [exact_cost h,Nat.add_zero,pow_add]
    ring
  rw [copies h r hr]
  split <;> norm_num

/-- Every later deadline is possible if the minimum is dropped. -/
theorem longer (b N d : ℕ) :
    ∃ w D, accepts w b N D ∧ stops w (N+b+3+d) := by
  obtain ⟨v,h⟩ := TwoEnds.sharp (N+b+2+d)
  have late : N+b+3 ≤ N+b+2+d+1 := by omega
  refine ⟨v,capacity (N+b+2+d),bridge.mpr ?_,?_⟩
  · exact ⟨h.1,count_before h.1 late h.2.1,
      h.2.2.1.trans_le (decreases h.1 (Nat.zero_le _) late),
      h.2.2.2.trans_le (move_before h.1 late)⟩
  rw [show N+b+3+d = N+b+2+d+1 by omega]
  exact ⟨by omega,h.2.2.2,fun _ le => no_new h (by omega) le⟩

end Earned
