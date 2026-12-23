import BatchGame

namespace DrawBatches

theorem between {a x b : Nat} {ds : List Nat} (lo : a≤x) (hi : x≤b)
    (h : votes ds a=votes ds b) : output ds x=output ds a := by
  have p := (ordered ds lo).1
  have q := (ordered ds hi).1
  exact (count_suffices _ _ _).mp (by omega)

/-- Too many consecutive possible thresholds. On each consecutive
    subinterval of length c+1 the first round must change at least once. -/
theorem impossible {N : Nat} (bs : List Nat) {live : Nat → Prop} (a : Nat)
    (all : ∀ x, a≤x → x≤a+capacity bs → live x) : ¬Solves N bs live := by
  induction bs generalizing live a with
  | nil =>
    intro one
    have := one a (a+1) (all _ (Nat.le_refl _) (Nat.le_add_right _ _))
      (all _ (Nat.le_succ _) (by rw [capacity];omega))
    omega
  | cons b bs ih =>
    rw [Solves]
    rintro ⟨ds,size,_,next⟩
    let c := capacity bs
    have every (j : Nat) (low : j≤b+1) : j≤votes ds (a+j*c) := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j prev =>
        have rel := prev (by omega)
        have lim := Nat.mul_le_mul_right c low
        have cap : a+(j+1)*c≤a+capacity (b::bs) := Nat.add_le_add_left lim _
        have monotone : a+j*c≤a+(j+1)*c := by rw [Nat.succ_mul];omega
        have strict : votes ds (a+j*c) ≠ votes ds (a+(j+1)*c) := by
          intro same
          have z := next (a+j*c) (all _ (by omega) (by omega))
          apply ih (a+j*c) _ z
          intro x l h
          have up : x≤a+(j+1)*c := by
            change x≤a+j*c+c at h
            rw [Nat.succ_mul]
            omega
          exact ⟨all _ (by omega) (by omega),between l up same⟩
        have inc := (ordered ds monotone).1
        omega
    have excess := Nat.le_trans (every _ (Nat.le_refl _)) (votes_le _ _)
    omega

theorem necessary {N : Nat} {bs : List Nat} (solves : Universal N bs) :
    N+1≤capacity bs := by
  by_cases high : N+1≤capacity bs
  · exact high
  exact (impossible bs 0 (live:=fun p => p≤N) (by intro x _ h;omega) solves).elim

end DrawBatches
