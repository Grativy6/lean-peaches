import Realize

/-! A sender who only sees the earlier gcd can report a sum of
prime colors. The recipient subtracts that sum from the corresponding
sum for the last reading. The gap is fixed throughout the code. -/
namespace PrimeWorkshop.Loop
open PrimeWorkshop.Handle
open CleanPeaches.CorpusReceipt

abbrev AtGap (d : ℕ) := {w : Case // gap w = d}
def Label {T : Type} (d : ℕ) (c : ℕ → T) :=
  ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → d+1 < p → p < q →
    q ≤ p+d → 2*p ≤ q+d → c p ≠ c q

def Before {T : Type} (d : ℕ) (f : ℕ → T) :=
  Decodes (fun a : AtGap d => f (prior a.val)) (fun a => a.val.p)
    (fun a => current a.val)

def Target {T : Type} (d : ℕ) (f : ℕ → T) :=
  Decodes (fun a : AtGap d => f a.val.p) (fun a => a.val.p)
    (fun a => current a.val)

def high (d x : ℕ) := x.primeFactors.filter (fun q => d+1 < q)

theorem before_pos (w : Case) : 0 < prior w :=
  Nat.gcd_pos_of_pos_right _ (Nat.choose_pos (Nat.sub_le ..))

theorem absent (w : Case) : ¬ w.p ∣ prior w :=
  fun h => (edge w.ok).1 (h.trans (Nat.gcd_dvd_right ..))

theorem member {q d x : ℕ} (h : 0 < x) :
    q ∈ high d x ↔ (Nat.Prime q ∧ q ∣ x) ∧ d+1 < q := by
  simp [high,Nat.mem_primeFactors,h.ne']

/-- Every prime greater than the denominator is retained. The
new prime was absent earlier, including when the test is zero. -/
theorem one_more {d : ℕ} (a : AtGap d) :
    high d (current a.val) = insert a.val.p (high d (prior a.val)) := by
  obtain ⟨w,rfl⟩ := a
  change high (gap w) (current w) = insert w.p (high (gap w) (prior w))
  ext q
  rw [Finset.mem_insert,member (positive w),member (before_pos w)]
  constructor
  · rintro ⟨⟨pr,hit⟩,big⟩
    by_cases old : q ∣ prior w
    · exact Or.inr ⟨⟨pr,old⟩,big⟩
    have new := crossing pr old hit
    rw [answer] at new
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr w.ok.1).mp new)
  · rintro (rfl|⟨⟨pr,old⟩,big⟩)
    · exact ⟨⟨w.ok.1,divides w⟩,w.ok.2.2⟩
    refine ⟨⟨pr,?_⟩,big⟩
    by_contra miss
    have step : gap w < w.n := by
      have pn := w.ok.1.pos
      have le := w.ok.2.1
      unfold gap
      omega
    exact big.not_ge (Nat.le_of_dvd (Nat.succ_pos _)
      ((crossing pr miss old).trans (neighbors w.g step).2))

variable {d : ℕ} {T : Type} {c : ℕ → T}

theorem ordered (x y : AtGap d) (lt : x.val.p < y.val.p)
    (same : current x.val = current y.val) :
    y.val.p ≤ x.val.p+d ∧ 2*x.val.p ≤ y.val.p+d := by
  have u := fits_row same
  have v := far same lt
  have a := x.val.ok.2.1
  have b := y.val.ok.2.1
  have i := x.property
  have j := y.property
  unfold gap at i j
  omega

theorem resolve (ok : Label d c) (x y : AtGap d)
    (same : current x.val = current y.val) (tag : c x.val.p = c y.val.p) : x.val.p = y.val.p := by
  have imp (a b : AtGap d) (lt : a.val.p < b.val.p)
      (eq : current a.val = current b.val) : c a.val.p ≠ c b.val.p := by
    have big : gap a.val + 1 < a.val.p := a.val.ok.2.2
    rw [a.property] at big
    have h := ordered a b lt eq
    exact ok _ _ a.val.ok.1 b.val.ok.1 big lt h.1 h.2
  rcases lt_trichotomy x.val.p y.val.p with lt|e|gt
  · exact False.elim (imp _ _ lt same tag)
  · exact e
  · exact False.elim (imp _ _ gt same.symm tag.symm)

theorem target_enough (ok : Label d c) : Target d c := by
  apply (decodes_iff ..).mpr
  exact fun x y h u => resolve ok x y u h

variable {G : Type} [AddCommGroup G]

def stamp (d : ℕ) (f : ℕ → G) (x : ℕ) := ∑ q ∈ high d x, f q

theorem difference (a : AtGap d) (f : ℕ → G) :
    stamp d f (current a.val) - stamp d f (prior a.val) = f a.val.p := by
  have out : a.val.p ∉ high d (prior a.val) :=
    fun h => absent _ ((member (before_pos _)).mp h).1.2
  rw [stamp,stamp,one_more a,Finset.sum_insert out,add_sub_cancel_right]

theorem earlier_enough {f : ℕ → G} (ok : Label d f) : Before d (stamp d f) := by
  apply (decodes_iff ..).mpr
  intro x y tag same
  apply resolve ok _ _ same
  change stamp d f (prior x.val) = stamp d f (prior y.val) at tag
  change current x.val = current y.val at same
  rw [←difference x f,←difference y f,same,tag]

#print axioms one_more
#print axioms target_enough
#print axioms earlier_enough
end PrimeWorkshop.Loop
