import Hold

/-! With r+1 batches, t additional queries beyond the fully adaptive
bound buy an erasure threshold (3*r+2)*(t+1), exclusive. -/
namespace MissingReply

def threshold (r t : ℕ) := (3*r+2)*(t+1)

theorem grow (r t : ℕ) : threshold (r+1) t = threshold r t + 3*(t+1) := by
  unfold threshold
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

theorem more {t u : ℕ} (le : t ≤ u) (r : ℕ) : threshold r t ≤ threshold r u :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right le 1)

def room (r h : ℕ) (s : Stock) (e : ℕ) :=
  ∃ t, total s + e + t ≤ h+1 ∧ e < threshold r t

variable {Q : Type} (ask : Test Q)

/-- Every choice of batch must still pay for the pair avoiding
a given singleton test. This bounds the adversary's erasure expense. -/
theorem three_bills {xs : List Q} {s : Stock} {e h t : ℕ} (all : live s)
    (le : xs.length ≤ h) (cover : capacity ask (h-xs.length) xs s e)
    (paid : h+1 = total s + e + t) :
    reserve ask xs s ≤ 3*(t+1) := by
  obtain ⟨a,b,c⟩ := all
  have u := cover 0 1 (by decide) a b
  have v := cover 1 2 (by decide) b c
  have w := cover 0 2 (by decide) a c
  unfold reserve
  unfold total at paid
  omega

theorem one_needed {s : Stock} {e h : ℕ} (ok : plan ask 1 h s e)
    (all : live s) : room 0 h s e := by
  rw [one_batch] at ok
  obtain ⟨xs,len,cover⟩ := ok
  obtain ⟨a,b,c⟩ := all
  have u := cover 0 1 (by decide) a b
  have v := cover 1 2 (by decide) b c
  have w := cover 0 2 (by decide) a c
  have cost := column_sum ask xs
  refine ⟨h+1-(total s+e),?_,?_⟩ <;> unfold total
  · omega
  simp only [threshold,Nat.mul_zero,Nat.zero_add]
  omega

theorem necessary {r h e : ℕ} {s : Stock} (ok : plan ask (r+1) h s e)
    (all : live s) : room r h s e := by
  induction r generalizing h e s with
  | zero => exact one_needed ask ok all
  | succ r ih =>
    have non : ¬resolved s := fun z => (by decide : (0:Model) ≠ 1) (z 0 1 all.1 all.2.1)
    have low := plan_lower ask ok non
    let t := h+1-(total s+e)
    have spent : h+1 = total s + e + t := by unfold t; omega
    refine ⟨t,spent.ge,?_⟩
    by_contra! big
    rw [grow] at big
    obtain ⟨xs,len,batch⟩ := ok
    have cover := (block_cap ask (h-xs.length) xs s e).mp
      (block_mono ask xs batch (fun _ _ h' => after_cap ask h'))
    have spare := three_bills ask all len cover spent
    obtain ⟨u,b,left,alive,weight,cost⟩ := preserve ask batch all (by omega)
    obtain ⟨t',small,bound⟩ := ih left alive
    have le : t' ≤ t := by omega
    have := more le r
    omega

#print axioms necessary
end MissingReply
