import Travel

/- Look for the first successful handoff. Zero is not a ring size. -/
namespace First
open RingJob Selection Travel

def worksAt (n : ℕ) : ℕ → Prop
  | 0 => False
  | h+1 => serves n (h+1)

def first (n h : ℕ) := worksAt n h ∧ ∀ d, worksAt n d → h≤d

theorem room {n h} (l : worksAt n h) : n+1<h := by
  cases h with
  | zero => exact False.elim l
  | succ h => exact (covers_iff _ _).mp (show serves n (h+1) from l).1

/-- Earlier does not mean cheaper unless the cost rule is monotone.
    This version works for every strictly increasing cost. -/
theorem least_cost {n h} (p : first n h) (bill : ℕ → ℕ) (rises : StrictMono bill)
    {d} (dWorks : worksAt n d) (ne : h≠d) : bill h < bill d :=
  rises (lt_of_le_of_ne (p.2 d dWorks) ne)

/-- The singleton all-changes prefix has no place left for a hold. -/
theorem seventeen : ¬ serves 16 17 := by
  exact fun p => (by decide : ¬16+1<17) ((covers_iff _ _).mp p.1)

/-- The alternating history returns to itself at shift two. -/
theorem eighteen : coverage 16 18 ∧ ¬ ∃ F : Word 18 → Fin 18, correct F := by
  refine ⟨(covers_iff _ _).mpr (by decide),?_⟩
  rintro ⟨F,p⟩
  let w : Word 18 := fun i => decide (i.val%2=0)
  have q : marked w := ⟨rfl,1,rfl⟩
  have e : move w 2=w := by
    funext i
    exact (by decide : ∀ j : Fin 18, decide ((2+j).val%2=0)=decide (j.val%2=0)) i
  have bad := obstruction p q 2 e
  exact (by decide : (⟨2,by decide⟩ : Fin 18) ≠ 0) bad

/- Direct finite check of all starting shifts. Does not invoke the
    arithmetical characterization of lengths. -/
set_option maxHeartbeats 800000 in
theorem reach19 :
    ∀ s : Fin 19, s≠0 → ∀ j : Fin 19, ∃ i : Fin 19, visit s i=j := by decide

theorem reader19 : correct (pick (h:=19)) := by
  refine ⟨fun _ p => (picked p).1,?_⟩
  intro w p s lit
  apply consistent p _ lit
  intro z g
  by_contra ne
  obtain ⟨j,off⟩ := p.2
  obtain ⟨i,rfl⟩ := reach19 z ne j
  exact Bool.noConfusion (off.symm.trans ((visited g i.val).trans p.1))

theorem nineteen : first 16 19 := by
  refine ⟨⟨(covers_iff 16 19).mpr (by decide),pick,reader19⟩,?_⟩
  intro h g
  have l := room g
  have ne : h≠18 := by
    rintro rfl
    exact eighteen.2 (show serves 16 18 from g).2
  omega

end First
