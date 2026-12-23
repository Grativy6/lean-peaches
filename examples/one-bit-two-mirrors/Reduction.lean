import Base

namespace Mirrors
open MirrorResidue

/-- On valid full words the one-break budget means reflection everywhere
except at the compulsory pair. The center is its own reflection. -/
theorem one_break_iff_reflects {c : Nat → Nat} (h : Good c) :
    AtMostOne c ↔ Reflects 182 c := by
  constructor
  · intro ho x hx
    unfold Ordinary at hx
    change c x = c (546-x)
    by_cases hlow : x ≤ 272
    · apply Classical.byContradiction; intro he
      have := ho _ _ ⟨hx.1,hlow,he⟩ (forced h)
      omega
    by_cases hcenter : x = 273
    · subst x
      rfl
    apply Classical.byContradiction; intro he
    have bad : Break c (546-x) :=
      ⟨by omega, by omega, by rw [show 546-(546-x) = x by omega]; exact Ne.symm he⟩
    have := ho _ _ bad (forced h)
    omega
  · intro hr
    have only (i : Nat) (hi : Break c i) : i = 182 := by
      unfold Break at hi
      apply Classical.byContradiction; intro he
      exact hi.2.2 (hr i (by unfold Ordinary; omega))
    exact fun i j hi hj => (only i hi).trans (only j hj).symm

/-- The global one-break problem, without fixing any prefix or palette.
The words on the right ignore the entries at 182 and 364. -/
theorem global_reduction :
    (∃ c, Good c ∧ Six c ∧ AtMostOne c) ↔
    ∃ p : Nat → Nat, Reflects 182 p ∧ PartialOK 182 p ∧
      (∀ i, Ordinary 182 i → p i < 6) ∧
      ∃ a b, a < 6 ∧ b < 6 ∧ a ≠ b ∧ Eligible 182 p a ∧ Eligible 182 p b := by
  constructor
  · rintro ⟨c,h,s,o⟩
    have hr := (one_break_iff_reflects h).mp o
    have hp : PartialOK 182 c := by
      intro x y hx hy hz
      exact h x y hx.1 hy.1 hz.2.1
    have eq : fill 182 c (c 182) (c 364) = c := by
      funext x
      unfold fill
      split
      · subst x; rfl
      split
      · subst x; rfl
      rfl
    refine ⟨c,hr,hp,fun i hi => s i hi.1 (by unfold Ordinary at hi; omega),
      c 182,c 364,s _ (by decide) (by decide),s _ (by decide) (by decide),?_⟩
    exact (completion_iff (by decide) hr hp).mp (by rw [eq]; exact h)
  · rintro ⟨p,hr,hp,hs,a,b,ha,hb,hne,ea,eb⟩
    have h : Good (fill 182 p a b) :=
      (completion_iff (by decide) hr hp).mpr ⟨hne,ea,eb⟩
    refine ⟨_,h,?_,(one_break_iff_reflects h).mpr ?_⟩
    · intro i hi hu
      unfold fill
      split
      · exact ha
      split
      · exact hb
      exact hs i (by unfold Ordinary; omega)
    · intro i hi
      rw [fill_ordinary hi,fill_ordinary (ordinary_reflect hi)]
      exact hr i hi


/-- Reflect the low half of the record across 273. Neither exceptional
position is consulted when checking the ordinary positions. -/
def projected (i : Nat) := entry (min i (546-i))

theorem projected_reflects : Reflects 182 projected := by
  intro i hi
  unfold Ordinary at hi
  unfold projected
  congr 1
  omega

theorem projected_six (i : Nat) (hi : Ordinary 182 i) : projected i < 6 := by
  unfold projected
  unfold Ordinary at hi
  exact six_entry _ (by omega) (by omega)

/-- Move 339 from pile 3 to pile 0 and clear 182 and 364.
As in the full certificate, all mask memberships are checked below. -/
private def mask (k : Nat) : Nat :=
  match k with
  | 0 => pile 0 ^^^ (1 <<< 339) ^^^ (1 <<< 364)
  | 3 => pile 3 ^^^ (1 <<< 339)
  | 5 => pile 5 ^^^ (1 <<< 182)
  | _ => pile k

private def maskTest (i : Nat) : Bool :=
  i == 182 || i == 364 ||
   ((mask (projected i)).testBit i &&
    (((mask (projected i) >>> i) &&& mask (projected i)) == 0))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
private theorem maskMember {i : Nat} (hi : Ordinary 182 i) :
    (mask (projected i)).testBit i = true ∧
    ((mask (projected i) >>> i) &&& mask (projected i)) = 0 := by
  have h : (List.range 545).all (fun t => maskTest (t+1)) = true := by decide +kernel
  have hq := List.all_eq_true.mp h (i-1) (List.mem_range.mpr (by unfold Ordinary at hi; omega))
  have hn : i ≠ 364 := hi.2.2.2
  rw [Nat.sub_add_cancel hi.1] at hq
  simpa [maskTest, hi.2.2.1, hn] using hq

theorem projected_partial : PartialOK 182 projected := by
  intro x y hx hy hz he eq
  have hzero := (maskMember hx).2
  have b := (maskMember hy).1
  have d := (maskMember hz).1
  rw [← he] at b
  rw [← eq] at d
  have hb := congrArg (fun q : Nat => q.testBit y) hzero
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,d,b,Nat.zero_testBit] at hb
  contradiction

/-- Exactly one of the six colors can fill a hole without offending the
ordinary positions. The holes must take distinct colors. -/
theorem projected_eligible_iff {a : Nat} (ha : a < 6) :
    Eligible 182 projected a ↔ a = 5 := by
  constructor
  · intro e
    have block (x y j : Nat) (hx : Ordinary 182 x) (hy : Ordinary 182 y)
        (hd : x+182=y ∨ x+2*182=y) (p : projected x = j) (q : projected y = j) :
        a ≠ j := by
      intro hj
      exact e x y hx hy hd (p.trans hj.symm) (q.trans hj.symm)
    have h0 := block 25 207 0 (by unfold Ordinary; omega) (by unfold Ordinary; omega)
      (by decide) rfl rfl
    have h1 := block 59 241 1 (by unfold Ordinary; omega) (by unfold Ordinary; omega)
      (by decide) rfl rfl
    have h2 := block 152 334 2 (by unfold Ordinary; omega) (by unfold Ordinary; omega)
      (by decide) rfl rfl
    have h3 := block 33 215 3 (by unfold Ordinary; omega) (by unfold Ordinary; omega)
      (by decide) rfl rfl
    have h4 := block 91 455 4 (by unfold Ordinary; omega) (by unfold Ordinary; omega)
      (by decide) rfl rfl
    omega
  · rintro rfl x y hx hy hd he he'
    have b := (maskMember hx).1
    have d := (maskMember hy).1
    rw [he] at b
    rw [he'] at d
    have z : ((mask 5 >>> (y-x)) &&& mask 5) = 0 := by
      rcases hd with h|h
      · rw [show y-x=182 by omega]; decide +kernel
      · rw [show y-x=364 by omega]; decide +kernel
    have hb := congrArg (fun q : Nat => q.testBit x) z
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,show y-x+x=y by omega,
      d,b,Nat.zero_testBit] at hb
    contradiction

theorem projected_no_pair {a b : Nat} (ha : a < 6) (hb : b < 6) :
    ¬ Good (fill 182 projected a b) := by
  intro h
  obtain ⟨hne, ea, eb⟩ :=
    (completion_iff (by decide) projected_reflects projected_partial).mp h
  exact hne (((projected_eligible_iff ha).mp ea).trans ((projected_eligible_iff hb).mp eb).symm)

end Mirrors
