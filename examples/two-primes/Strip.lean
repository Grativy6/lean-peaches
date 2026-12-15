import Price
import CleanPeaches.Translation.Disclosure

/-! The sender only needs two dot tests on the aligned rows. The same
two-bit word works for every allowed window. Only its prefix is needed. -/
noncomputable section
namespace TwoPrimes
open PrimeWorkshop.Eleven CleanPeaches.Disclosure
variable {p q D a b : ℕ} [Fact p.Prime] [Fact q.Prime]

def lit (row : ℤ → ℤ) : Bool := decide (row 2 = 2)

def strip (rows : (ℤ → ℤ) × (ℤ → ℤ)) : List Bool :=
  [decide (lit rows.1 = lit rows.2), lit rows.1]

theorem lamp (hp : 7 ≤ p) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    lit (fun u => count p a (a*u)) = lit (fun u => count p b (b*u)) ↔
      orientation p a = orientation p b := by
  rw [←aligned_iff hp ha hb]
  have unit : legendreSym p (rhs 1 2) ≠ 0 := by
    rw [show rhs 1 2 = 6 by decide]
    exact small p (a:=6) (by decide) hp
  have pair {x : ℕ} (hx : ¬ p ∣ x) :
      count p x (x*2) = 0 ∨ count p x (x*2) = 2 := by
    have val := scale p (nonzero p hx) 2
    have two {i : ℤ} (nz : legendreSym p i ≠ 0) :
        legendreSym p i = 1 ∨ legendreSym p i = -1 :=
      legendreSym.eq_one_or_neg_one p (mt (legendreSym.eq_zero_iff p _).mpr nz)
    rcases two (nonzero p hx) with h|h <;> rcases two unit with k|k <;>
      rw [h,k] at val <;> omega
  constructor
  · intro eq
    simp only [lit,decide_eq_decide] at eq
    have tie : count p a (a*2) = count p b (b*2) := by
      have := pair ha
      have := pair hb
      omega
    apply (same_class p hp (nonzero p ha) (nonzero p hb)).mpr
    apply mul_right_cancel₀ unit
    rw [← scale p (nonzero p ha),← scale p (nonzero p hb),tie]
  · intro e
    exact congrArg lit (funext e)

private theorem comparison (s t a b x y z w : Bool)
    (p : s = t ↔ x = y) (q : a = b ↔ z = w)
    (bit : decide (s = a) = decide (t = b)) :
    decide (x = z) = decide (y = w) := by
  revert p q bit
  cases s <;> cases t <;> cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> cases w <;> decide

private theorem recover (s t a b : Bool)
    (both : decide (s = a) = decide (t = b) ∧ s = t) : s = t ∧ a = b := by
  revert both
  cases s <;> cases t <;> cases a <;> cases b <;> decide

/-- One universal word. A zero-length prefix, its first bit, or both bits
recover precisely the requested distinctions at the proved optimal width. -/
theorem strip_exact (h : Frame p q) (D : ℕ) :
    Exact (fun x : Source p q D => raw p q x.val) (fun x => target p q x.val)
      (fun x => (strip (target p q x.val)).take (fee p q D)) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ read
  refine ⟨?_,fun eq => congrArg (fun t => (strip t).take (fee p q D)) eq⟩
  have same := (raw_pair ha).mp read
  change (strip (target p q a)).take (fee p q D) =
    (strip (target p q b)).take (fee p q D) → target p q a = target p q b
  have c := lamp h.low ha.2.2.1 hb.2.2.1
  have d := lamp (h.low.trans h.lt.le) ha.2.2.2 hb.2.2.2
  unfold fee
  split
  next short =>
    have := ha.2.1
    have := hb.2.1
    rcases lt_trichotomy a b with lo|eq|hi
    · have := first_lower h lo same
      omega
    · rw [eq]; exact fun _ => rfl
    · have := first_lower h hi (together_symm same)
      omega
  next =>
    split
    next first =>
      intro chip
      apply parity_reads h first ha hb same
      simp only [strip,target,List.take_succ_cons,List.take_zero,List.cons.injEq,
        and_true] at chip
      unfold parity
      exact comparison _ _ _ _ _ _ _ _ c d chip
    next =>
      intro chips
      simp only [strip,target,List.take_succ_cons,List.take_zero,List.cons.injEq,
        and_true] at chips
      rw [answer h ha hb,←c,←d]
      exact recover _ _ _ _ chips
end TwoPrimes
