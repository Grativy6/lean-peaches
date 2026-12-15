import Cutoff

/-! From arbitrarily many prime verdicts to a finite test on each class. -/
namespace PrimeWorkshop.Small

variable {A : Type*} {f : ℕ → A} {q : ℕ}

/-- For every point outside the specified output class there is a
small prime whose fixed residue cuts it out. -/
def separates (q : ℕ) (f : ℕ → A) :=
  ∀ x z, f z ≠ f x → ∃ p, small q p ∧ rem p z ≠ rem p x ∧
    ∀ y, f y = f x → rem p y = rem p x

private theorem forward (sep : separates q f) {xs ys : List ℕ}
    (sameOld : same (small q) xs ys) (a : A) (h : common f xs a) : common f ys a := by
  intro z hz
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (mt sameOld.1.mp (List.ne_nil_of_mem hz))
  by_contra ne
  have eq := h x hx
  obtain ⟨p,hp,diff,fixed⟩ := sep x z (by rwa [eq])
  have old : common (rem p) xs (rem p x) :=
    fun y hy ↦ fixed y ((h y hy).trans eq.symm)
  exact diff (((sameOld.2 p hp _).mp old) z hz)

theorem enough (sep : separates q f) : safe (small q) f := by
  intro xs ys h
  have rev : same (small q) ys xs := ⟨h.1.symm,fun p hp r ↦ (h.2 p hp r).symm⟩
  exact ⟨h.1,fun a ↦ ⟨forward sep h a,forward sep rev a⟩⟩

theorem enlarge (h : safe (small q) f) : safe Nat.Prime f := by
  intro xs ys sameOld
  exact h xs ys ⟨sameOld.1,fun p hp ↦ sameOld.2 p hp.1⟩

theorem necessary [Fintype A] (bound : Fintype.card A ≤ q) (h : safe Nat.Prime f) :
    separates q f := by
  classical
  intro x z ne
  let block := primorial q
  have sameRes (y p : ℕ) (hp : small q p) : rem p (y%block) = rem p y :=
    Nat.mod_mod_of_dvd y (hp.1.dvd_primorial_iff.mpr hp.2)
  have period (y : ℕ) := forced_period bound h y (y%block) (sameRes y)
  let xs := x :: (x+block) :: ((List.range block).filter fun y ↦ decide (f y=f x))
  have hx : x ∈ xs := List.mem_cons_self
  have all : common f xs (f x) := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hrest
    · rfl
    rcases List.mem_cons.mp hrest with rfl | inside
    · exact shift bound h x
    exact of_decide_eq_true (List.mem_filter.mp inside).2
  by_contra miss
  apply ne
  refine extend h hx all ?_
  intro p hp consistent
  have atEnd := consistent (x+block) (by simp [xs])
  have div : p ∣ block := (Nat.modEq_iff_dvd' (show x ≤ x+block by omega)).mp atEnd.symm
    |>.trans (dvd_of_eq (by omega))
  have key : small q p := ⟨hp,hp.dvd_primorial_iff.mp div⟩
  by_contra bad
  refine miss ⟨p,key,bad,?_⟩
  intro y hy
  have inside : y%block ∈ xs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (primorial_pos _)),
       decide_eq_true ((period y).trans hy)⟩))
  exact (sameRes y p key).symm.trans (consistent _ inside)

theorem classify [Fintype A] (bound : Fintype.card A ≤ q) :
    safe Nat.Prime f ↔ separates q f :=
  ⟨necessary bound, fun h ↦ enlarge (enough h)⟩

theorem small_iff [Fintype A] (bound : Fintype.card A ≤ q) :
    safe Nat.Prime f ↔ safe (small q) f :=
  ⟨fun h ↦ enough (necessary bound h), enlarge⟩

/-- The cutoff is attained at each prime. -/
def at_prime (p : ℕ) [Fact p.Prime] (n : ℕ) : Fin p := ⟨n%p,Nat.mod_lt _ (Fact.out : p.Prime).pos⟩

theorem attained (p : ℕ) [Fact p.Prime] :
    safe Nat.Prime (at_prime p) ∧ ¬ safe (small (p-1)) (at_prime p) := by
  have hp := (Fact.out : p.Prime)
  constructor
  · intro xs ys h
    refine ⟨h.1,?_⟩
    intro a
    simpa only [common,rem,at_prime,Fin.ext_iff] using h.2 p hp a.val
  · intro h
    have hz : same (small (p-1)) [0] [0,primorial (p-1)] := by
      refine ⟨by simp, ?_⟩
      rintro t ⟨ht,low⟩ r
      simp [common,rem,Nat.mod_eq_zero_of_dvd (ht.dvd_primorial_iff.mpr low)]
    have all := (h _ _ hz).2 (at_prime p 0)
    have eq := all.mp (by simp [common]) (primorial (p-1)) (by simp)
    have div : p ∣ primorial (p-1) :=
      Nat.dvd_of_mod_eq_zero (by simpa [at_prime] using congrArg Fin.val eq)
    have := hp.dvd_primorial_iff.mp div
    have := hp.pos
    omega

#print axioms classify
#print axioms small_iff
#print axioms attained
end PrimeWorkshop.Small
