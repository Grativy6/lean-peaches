import Gate

namespace Mirrors.Gate
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def Changed (c : Nat → Nat) (i : Nat) : Prop :=
  0 < i ∧ i ≤ 545 ∧ locked.testBit i = true ∧ c i ≠ entry i

def Cover (c : Nat → Nat) (t : Nat) (xs : List Nat) : Prop :=
  ∀ i, Changed c i → t.testBit i = false → i ∈ xs

variable {c : Nat → Nat} {t a b i j z : Nat} {xs : List Nat}

theorem mem_ins (i t : Nat) : (ins t i).testBit i = true := by
  simp [ins, Nat.testBit_shiftLeft]

theorem smaller (xs : List Nat) (ha : a ∈ xs) :
    (xs.erase a).length < xs.length := by
  have h : 0 < xs.length := List.length_pos_of_mem ha
  rw [List.length_erase_of_mem ha]
  omega

theorem prev {u : Nat} (h : (ins t a).testBit u = false) :
    t.testBit u = false ∧ u ≠ a := by
  constructor
  · simp [ins,Nat.testBit_or] at h
    exact h.1
  · rintro rfl
    simp [mem_ins] at h

theorem remove (f : Cover c t xs) (a : Nat) : Cover c (ins t a) (xs.erase a) := by
  intro i hi out
  apply (List.mem_erase_of_ne (prev out).2).mpr
  exact f i hi (prev out).1

theorem more (f : Cover c t xs) (a : Nat) : Cover c (ins t a) xs :=
  fun i hi h => f i hi (prev h).1

theorem hit (h : Good c) (P : 0 < i) (Q : i ≤ 545) (e : edge t i (c i) a b = true) :
    (Changed c a ∧ t.testBit a = false) ∨ (Changed c b ∧ t.testBit b = false) := by
  simp only [edge,held,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    beq_iff_eq,Bool.or_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨aa,ab⟩,ac⟩,ad⟩,ae⟩,⟨⟨⟨⟨ba,bb⟩,bc⟩,bd⟩,be⟩⟩,rel⟩ := e
  by_cases ca : c a = entry a
  · by_cases cb : c b = entry b
    · have A := ca.trans ac
      have B := cb.trans bc
      exfalso
      rcases rel with (r|r)|⟨_,r⟩
      · exact h a b ad bd (by omega) (A.trans B.symm) (by rw [r,A])
      · exact h i a P ad (by omega) A.symm (by rw [r,B])
      · exact h i i P P (by omega) rfl (by rw [r,A])
    · exact Or.inr ⟨⟨bd,be,ba,cb⟩,bb⟩
  · exact Or.inl ⟨⟨ad,ae,aa,ca⟩,ab⟩

theorem pack_bound (h : Good c) (P : 0 < i) (Q : i ≤ 545) {k : Nat}
    (f : Cover c t xs) (e : pack i (c i) k t z = true) : k ≤ xs.length := by
  induction k generalizing t z xs with
  | zero => omega
  | succ k ih =>
    simp only [pack, Bool.and_eq_true] at e
    rcases hit h P Q e.1 with ⟨d,out⟩ | ⟨d,out⟩
    · have hn := smaller xs (f _ d out)
      have := ih (more (remove f (lo z)) (hi z)) e.2
      omega
    · have hn := smaller xs (f _ d out)
      have := ih (remove (more f (lo z)) (hi z)) e.2
      omega

/-- Checked search trees certify a lower bound on the number of changes
outside the already charged set. -/
theorem sound (h : Good c) (hs : Six c) {k : Nat} (f : Cover c t xs)
    (known : ∀ p, t.testBit p = true → Changed c p)
    (test : check k t z = true) : k ≤ xs.length := by
  induction k generalizing t z xs with
  | zero => omega
  | succ k ih =>
    have next {b w : Nat} (d : Changed c b) (out : t.testBit b = false)
        (child : check k (ins t b) w = true) : k+1 ≤ xs.length := by
      have kn : ∀ p, (ins t b).testBit p = true → Changed c p := by
        intro p hp
        simp only [ins, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
          Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero] at hp
        rcases hp with e | e
        · exact known _ e
        · have eq : p = b := by omega
          exact eq.symm ▸ d
      have := ih (remove f b) kn child
      have := smaller xs (f b d out)
      omega
    simp only [check,Bool.and_eq_true] at test
    have d := known (lo z) test.1
    have hj := List.all_eq_true.mp test.2 (c (lo z)) (List.mem_range.mpr (hs _ d.1 d.2.1))
    rw [Bool.or_eq_true] at hj
    rcases hj with hj|hj
    · exact (d.2.2.2 (beq_iff_eq.mp hj).symm).elim
    · split at hj
      · simp only [Bool.and_eq_true, Bool.or_eq_true,beq_iff_eq] at hj
        rcases hit h d.1 d.2.1 hj.1.1 with ⟨e,out⟩|⟨e,out⟩
        · exact next e out hj.1.2
        · rcases hj.2 with r|r
          · rw [←r] at e out
            exact next e out hj.1.2
          · exact next e out r
      · exact pack_bound h d.1 d.2.1 f hj

end Mirrors.Gate
