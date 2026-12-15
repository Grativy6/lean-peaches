import Answers

/-! A small witness for failure of a new question. All natural inputs are allowed.
The proof uses the existence of every point in an arithmetic progression. -/
namespace PrimeWorkshop.Small
variable {A : Type*} {tests : ℕ → Prop} {f : ℕ → A}

def pairTest (tests : ℕ → Prop) (f : ℕ → A) :=
  ∀ u v z : ℕ, f v = f u →
    (∀ p, tests p → rem p v = rem p u → rem p z = rem p u) → f z = f u

theorem pair_needed (h : safe tests f) : pairTest tests f := by
  intro u v z eq matchPair
  apply extend h (xs:=[u,v]) (by simp) (by simp [common,eq])
  exact fun p hp hit ↦ matchPair p hp (hit v (by simp))

/-- The shortest positive gap in one answer class tiles that whole class. -/
theorem progression (pass : pairTest tests f) (a : A)
    (existsGap : ∃ d, 0<d ∧ ∃ x, f x=a ∧ f (x+d)=a) :
    ∃ u d, 0<d ∧ f u=a ∧ f (u+d)=a ∧ ∀ y, f y=a ↔ y%d=u%d := by
  classical
  let d := Nat.find existsGap
  obtain ⟨pos,u,hu,step⟩ := Nat.find_spec existsGap
  change 0<d at pos
  change f (u+d)=a at step
  have close (x y : ℕ) (hx : f x=a) (hy : f y=a) (lt : x<y) : d ≤ y-x :=
    Nat.find_min' existsGap ⟨by omega,x,hx,by rwa [Nat.add_sub_of_le lt.le]⟩
  have forward (t : ℕ) (h : t%d=u%d) : f t=a := by
    rw [← hu]
    apply pass u (u+d) t (step.trans hu.symm)
    intro p _ eq
    have dv : p ∣ d := by
      have k := (Nat.modEq_iff_dvd' (show u ≤ u+d by omega)).mp
        (show u ≡ u+d [MOD p] from eq.symm)
      simpa using k
    exact Nat.ModEq.of_dvd dv h
  refine ⟨u,d,pos,hu,step,fun y ↦ ⟨fun hy ↦ ?_,forward y⟩⟩
  let z := u%d + d*(y/d)
  have hz : z%d = u%d := by simp [z,Nat.add_mod]
  have h₀ := forward z hz
  have sum := Nat.mod_add_div y d
  have e : z=y := by
    have low := Nat.mod_lt u pos
    have high := Nat.mod_lt y pos
    have x := close z y h₀ hy
    have k := close y z hy h₀
    unfold z at *
    omega
  rwa [e] at hz

private theorem forward (pass : pairTest tests f) {xs ys : List ℕ} (old : same tests xs ys)
    (a : A) (all : common f xs a) : common f ys a := by
  intro z hz
  have fixedOnList (u p : ℕ) (hp : tests p)
      (fixed : ∀ y, f y=a → rem p y=rem p u) : rem p z=rem p u :=
    ((old.2 p hp _).mp (fun y hy ↦ fixed y (all y hy))) _ hz
  by_cases gap : ∃ d, 0<d ∧ ∃ x, f x=a ∧ f (x+d)=a
  · obtain ⟨u,d,_,hu,step,rule⟩ := progression pass a gap
    rw [←hu]
    apply pass u (u+d) z (step.trans hu.symm)
    intro p hp eq
    apply fixedOnList u p hp
    intro y hy
    have k := (Nat.modEq_iff_dvd' (show u ≤ u+d by omega)).mp
      (show u ≡ u+d [MOD p] from eq.symm)
    have dv : p ∣ d := by simpa using k
    exact Nat.ModEq.of_dvd dv ((rule y).mp hy)
  · obtain ⟨u,mem⟩ := List.exists_mem_of_ne_nil _ (mt old.1.mp (List.ne_nil_of_mem hz))
    have hu := all u mem
    rw [←hu]
    apply pass u u z rfl
    intro p hp _
    apply fixedOnList u p hp
    intro y hy
    rcases lt_trichotomy y u with lt|eq|gt
    · exact False.elim (gap ⟨u-y,by omega,y,hy,by rwa [Nat.add_sub_of_le lt.le]⟩)
    · exact congrArg _ eq
    · exact False.elim (gap ⟨y-u,by omega,u,hu,by rwa [Nat.add_sub_of_le gt.le]⟩)

theorem pair_iff : safe tests f ↔ pairTest tests f := by
  refine ⟨pair_needed,?_⟩
  intro pass xs ys h
  have rev : same tests ys xs := ⟨h.1.symm,fun p hp r ↦ (h.2 p hp r).symm⟩
  exact ⟨h.1,fun a ↦ ⟨forward pass h a,forward pass rev a⟩⟩

#print axioms progression
#print axioms pair_iff
end PrimeWorkshop.Small
