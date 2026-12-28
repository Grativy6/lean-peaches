import ArrowTree

noncomputable section
namespace Marked
open Twelve

theorem stable (A B : Space) {m : ℕ} (hm : m ∈ Twelve.all) :
    chosen A B m - actual A B (just center) = (1/12:ℝ) • geom (corner m).1 := by
  have hs : (corner m).2 = (0,0) := by simpa using List.all_eq_true.mp fifty.2 m hm
  have hc : corner m = just (corner m).1 := Prod.ext rfl hs
  rw [centered_sum]
  exact (congrArg (actual A B) hc).trans (actual_just _ _ _)

theorem different {A B : Space} (F : Frame A B) {m n : ℕ}
    (hm : m ∈ Twelve.all) (hn : n ∈ Twelve.all) :
    chosen A B m = chosen A B n ↔ m=n := by
  obtain ⟨_,a,b,c⟩ := listed hm
  have u := (listed hn).2.1
  rw [coincide F (by omega) (by omega)]
  unfold aliases;omega

theorem register : Twelve.all.length=50 ∧ Twelve.all.Nodup ∧ arrows.length=12 ∧
    0 < target/144 := by
  refine ⟨by decide +kernel,by decide +kernel,first_six.2.1,?_⟩
  unfold target
  linarith [Real.sqrt_nonneg (5:ℝ)]

theorem response {A B : Space} (F : Frame A B) {m i : ℕ}
    (hm : m ∈ Twelve.all) (hi : i < 13) :
    available A B [i] m ↔ m.testBit i = false := by
  rw [survives F _ hm]
  by_cases j : i < 12
  · simp [intact,j]
  · have u : i=12 := by omega
    have t : m < 2^12 := lt_trans (listed hm).2.1 (by decide)
    simp [intact,u,Nat.testBit_lt_two_pow t]

theorem blind {A B : Space} (F : Frame A B) {m : ℕ} (hm : m ∈ Twelve.all) :
    (available A B [6,7] m ↔ available A B [8,9] m) ∧
    (available A B [6,7] m ↔ available A B [10,11] m) := by
  let absent := fun (n i j : ℕ) => n.testBit i || n.testBit j
  have T : Twelve.all.all (fun n =>
      (absent n 6 7 == absent n 8 9) && (absent n 6 7 == absent n 10 11)) = true := by
    decide +kernel
  have h := List.all_eq_true.mp T m hm
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  have link : ∀ i j : ℕ, i < 12 → j < 12 → (available A B [i,j] m ↔ absent m i j = false) := by
    intro i j u v
    rw [survives F _ hm]
    simp [intact,absent,u,v]
  rw [link 6 7 (by decide) (by decide),link 8 9 (by decide) (by decide),
      link 10 11 (by decide) (by decide),←h.1,←h.2]
  simp

end Marked
