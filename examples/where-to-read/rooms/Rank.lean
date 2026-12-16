import ProductPair

/-! A bound on the price of making the same field readable at every
test number. Primes through 2d can be colored by a rank. Beyond 2d,
no two primes can be confused at gap d, so they share one color. -/
noncomputable section
namespace PrimeWorkshop.Loop
open PrimeWorkshop.Handle
open Finset
open scoped Classical

def Width (d k : ℕ) :=
  ∀ S : Finset ℕ, allowed d S → shares d S → S.card ≤ k

variable {d k p q : ℕ}

/-- Every simultaneous tie needs distinct colors. -/
theorem lower {T : Type} [Fintype T] {f : ℕ → T} (ok : Label d f) :
    Width d (Fintype.card T) := by
  intro S good tie
  have adj := necessary tie
  have inj : Set.InjOn f S := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with lt|e|gt
    · have h := adj a ha b hb lt
      exact False.elim (ok a b (good _ ha).1 (good _ hb).1 (good _ ha).2 lt h.1 h.2 eq)
    · exact e
    · have h := adj b hb a ha gt
      exact False.elim (ok b a (good _ hb).1 (good _ ha).1 (good _ hb).2 gt h.1 h.2 eq.symm)
  rw [←card_image_of_injOn inj]
  exact card_le_univ _

def Fits (d x : ℕ) (S : Finset ℕ) :=
  allowed d S ∧ compatible d S ∧ ∀ p ∈ S, p ≤ x

theorem peak (d x : ℕ) : ∃ S : Finset ℕ, Fits d x S ∧
    ∀ T : Finset ℕ, Fits d x T → T.card ≤ S.card := by
  let A := (range (x+1)).powerset.filter (Fits d x)
  have mem (s : Finset ℕ) : s ∈ A ↔ Fits d x s := by
    refine ⟨fun m => (mem_filter.mp m).2,fun h => ?_⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun p m =>
      mem_range.mpr (Nat.lt_succ_of_le (h.2.2 p m))),h⟩
  have non : A.Nonempty := ⟨∅,(mem _).mpr (by simp [Fits,allowed,compatible])⟩
  obtain ⟨s,m,b⟩ := exists_max_image A card non
  exact ⟨s,(mem _).mp m,fun t fit => b t ((mem _).mpr fit)⟩

def depth (d x : ℕ) := (peak d x).choose.card

theorem positive_depth (h : Nat.Prime p) (big : d+1 < p) : 0 < depth d p := by
  have ok : Fits d p {p} := by simp [Fits,allowed,compatible,h,big]
  exact (show 0 < ({p} : Finset ℕ).card by simp).trans_le
    ((peak d p).choose_spec.2 _ ok)

theorem within (bound : Width d k) (p : ℕ) : depth d p ≤ k := by
  obtain ⟨legal,comp,_⟩ := (peak d p).choose_spec.1
  exact bound _ legal ((all_together legal).mpr comp)

/-- Every earlier member fits below q too. The upper-window condition
uses q ≤ 2d and the lower-window condition uses the doubling inequality. -/
theorem deeper (hq : Nat.Prime q) (big : d+1 < p) (lt : p < q)
    (short : q ≤ 2*d) (hi : 2*p ≤ q+d) : depth d p < depth d q := by
  let S := (peak d p).choose
  have ok : Fits d p S := (peak d p).choose_spec.1
  obtain ⟨good,comp,top⟩ := ok
  have add : Fits d q (insert q S) := by
    refine ⟨?_,?_,?_⟩
    · intro r hr
      rcases mem_insert.mp hr with rfl|m
      · exact ⟨hq,big.trans lt⟩
      · exact good _ m
    · intro r hr u hu e
      rcases mem_insert.mp hr with same|m <;> rcases mem_insert.mp hu with same'|n
      · omega
      · have := top u n
        omega
      · have := top r m
        have := (good r m).2
        omega
      · exact comp _ m _ n e
    · intro r hr
      rcases mem_insert.mp hr with rfl|m
      · exact le_rfl
      · exact (top r m).trans lt.le
  have out : q ∉ S := fun m => lt.not_ge (top _ m)
  have le := (peak d q).choose_spec.2 _ add
  rw [card_insert_of_notMem out] at le
  exact le

def tint (d k p : ℕ) : ZMod (k+1) := if p ≤ 2*d then (depth d p : ZMod (k+1)) else 0

theorem one_more_color (bound : Width d k) : Label d (tint d k) := by
  intro i j pi pj big lt lo hi eq
  have small : i ≤ 2*d := by omega
  have a := within bound i
  have b := within bound j
  have v := congrArg ZMod.val eq
  unfold tint at v
  rw [ite_eq_left small,ZMod.val_natCast_of_lt (Nat.lt_succ_of_le a)] at v
  by_cases s : j ≤ 2*d
  · rw [ite_eq_left s,ZMod.val_natCast_of_lt (Nat.lt_succ_of_le b)] at v
    exact (deeper pj big lt s hi).ne v
  · rw [ite_eq_right s,ZMod.val_zero] at v
    exact (positive_depth pi big).ne' v

theorem price_bound (bound : Width d k) :
    ∃ f : ℕ → ZMod (k+1), Before d f :=
  ⟨_,earlier_enough (one_more_color bound)⟩

#print axioms lower
#print axioms deeper
#print axioms price_bound
end PrimeWorkshop.Loop
