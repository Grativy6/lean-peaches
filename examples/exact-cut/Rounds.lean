import Pack

/-! Sufficient batches. As long as all three explanations survive,
every nonconstant question costs at least one mark or one erasure.
If at most two remain, the next batch can focus on that pair. -/
namespace MissingReply

variable {Q : Type} (ask : Test Q)

theorem spend_all {xs : List Q} (acts : changing ask xs) (s : Stock) (e : ℕ) :
    block ask (fun u b => live u → live s ∧ total u + b + xs.length ≤ total s + e) xs s e := by
  induction xs generalizing s e with
  | nil => exact fun a => ⟨a,le_refl _⟩
  | cons x xs ih =>
    obtain ⟨i,j,ne⟩ := acts x (by simp)
    have rest : changing ask xs := fun y h => acts y (by simp [h])
    rw [block]
    constructor
    · intro er
      apply block_mono ask xs (ih rest s (e-1))
      intro a b leaf h
      obtain ⟨before,cost⟩ := leaf h
      rw [List.length_cons]
      exact ⟨before,by omega⟩
    · intro bit
      apply block_mono ask xs (ih rest (revise s (ask x) bit) e)
      intro u b leaf h
      obtain ⟨before,cost⟩ := leaf h
      have live_now : live s := by
        unfold live revise at before
        unfold live
        split_ifs at before <;> omega
      have all (a : Model) : 0 < s a := by
        fin_cases a
        · exact live_now.1
        · exact live_now.2.1
        · exact live_now.2.2
      have decrease := spends (all i) (all j) ne bit
      rw [List.length_cons]
      exact ⟨live_now,by omega⟩

theorem enough {key : Model → Q} (ok : targets ask key)
    {r h e : ℕ} {s : Stock} (all : live s) (yes : room r h s e) :
    plan ask (r+1) h s e := by
  induction r generalizing h e s with
  | zero => exact pack_finish ask ok all yes
  | succ r ih =>
    obtain ⟨t,price,cap⟩ := yes
    by_cases short : e < threshold 0 t
    · exact any_rounds ask (pack_finish ask ok all ⟨t,price,short⟩) _
    simp only [threshold,Nat.mul_zero,Nat.zero_add] at short
    let xs := pack key (s 0+t) (s 1+t) (s 2+t)
    have len : xs.length = total s + 3*t := by
      unfold xs total
      rw [pack_length]
      omega
    have lenok : xs.length ≤ h := by omega
    have reserved : capacity ask (h-xs.length) xs s e := by
      apply pack_cap ask ok <;> omega
    have guarantee := (block_cap ask (h-xs.length) xs s e).mpr reserved
    have acts := spend_all ask (not_constant ask ok (s 0+t) (s 1+t) (s 2+t)) s e
    change block ask (fun u b => live u → live s ∧ total u + b + xs.length ≤ total s + e) xs s e at acts
    have both := (block_both ask xs s e).mpr ⟨guarantee,acts⟩
    refine ⟨xs,lenok,block_mono ask xs both ?_⟩
    rintro u b ⟨lim,cost⟩
    by_cases up : live u
    · have bill := (cost up).2
      have min : 3 ≤ total u := by unfold total; unfold live at up; omega
      rw [grow] at cap
      exact ih up ⟨t,by omega,by omega⟩
    exact any_rounds ask (last_pair ask ok up lim) r

def roundCost (r e f : ℕ) := movingCost e f + e / (3*r+2)

/-- r is the number of opportunities to change the remaining questions,
so there are r+1 batches. -/
theorem rounds_iff {key : Model → Q} (ok : targets ask key) (r h e f : ℕ) :
    plan ask (r+1) h (start f) e ↔ roundCost r e f ≤ h := by
  have all : live (start f) := by simp [live,start]
  have eq : total (start f) + e = movingCost e f + 1 := by
    unfold total start movingCost
    omega
  have div (t : ℕ) : e < threshold r t ↔ e / (3*r+2) ≤ t := by
    unfold threshold
    rw [Nat.mul_comm,←Nat.div_lt_iff_lt_mul (by omega)]
    omega
  constructor
  · intro yes
    obtain ⟨t,price,small⟩ := necessary ask yes all
    rw [div] at small
    unfold roundCost
    omega
  intro le
  unfold roundCost at le
  exact enough ask ok all ⟨_,by rw [eq]; omega,(div _).mpr (le_refl _)⟩

#print axioms rounds_iff
end MissingReply
