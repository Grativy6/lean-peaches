import Interpolation

/- A binary ending (d,r) speaks for every n with n % 2^d = r.
   "First" says the last digit genuinely matters. At depth 0 no digits
   are needed. The empty test and the always-true test are allowed. -/
noncomputable section
namespace Window.Cover
open Finset Polynomial
open scoped Classical

abbrev End := ℕ × ℕ

def Fits (a : End) (n : ℕ) : Prop := n % 2^a.1 = a.2

def Forces (P : ℕ → Prop) (d n : ℕ) : Prop :=
  ∀ z : ℕ, n ≡ z [MOD 2^d] → P z

def First (P : ℕ → Prop) (a : End) : Prop :=
  a.2 < 2^a.1 ∧ Forces P a.1 a.2 ∧ ∀ d < a.1, ¬Forces P d a.2

def Stable (P : ℕ → Prop) (D : ℕ) : Prop := ∀ n, P n → Forces P D n

def book (P : ℕ → Prop) (D : ℕ) : Finset End :=
  ((range (D+1)) ×ˢ (range (2^D))).filter (First P)

def Exact (P : ℕ → Prop) (s : Finset End) : Prop :=
  ∀ n, P n ↔ ∃ a ∈ s, Fits a n

theorem shift_forces {P : ℕ → Prop} {d n m : ℕ} (same : n ≡ m [MOD 2^d]) :
    Forces P d n ↔ Forces P d m :=
  ⟨fun h z e => h z (same.trans e),fun h z e => h z (same.symm.trans e)⟩

theorem mem_book {P : ℕ → Prop} {D : ℕ} {a : End} :
    a ∈ book P D ↔ a.1 ≤ D ∧ First P a := by
  simp only [book,mem_filter,mem_product,mem_range,Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
    ⟨⟨h.1,h.2.1.trans_le (Nat.pow_le_pow_right (by decide) h.1)⟩,h.2⟩⟩

theorem First.holds {P : ℕ → Prop} {a : End} (h : First P a) : P a.2 :=
  h.2.1 _ (Nat.ModEq.refl _)

theorem First.admits {P : ℕ → Prop} {a : End} {n : ℕ} (h : First P a)
    (fit : Fits a n) : P n :=
  h.2.1 _ (show a.2 % 2^a.1 = n % 2^a.1 by rw [Nat.mod_eq_of_lt h.1,fit])

theorem exact_book {P : ℕ → Prop} {D : ℕ} (stable : Stable P D) :
    Exact P (book P D) := by
  intro n
  refine ⟨fun hn => ?_,fun ⟨_,ha,fit⟩ => (mem_book.mp ha).2.admits fit⟩
  have ex : ∃ d, Forces P d n := ⟨D,stable n hn⟩
  let d := Nat.find ex
  have bound : d ≤ D := Nat.find_min' ex (stable n hn)
  have mod : n ≡ n%2^d [MOD 2^d] := (Nat.mod_mod _ _).symm
  refine ⟨(d,n%2^d),mem_book.mpr ⟨bound,Nat.mod_lt _ (Nat.two_pow_pos _),
    (shift_forces mod).mp (Nat.find_spec ex),?_⟩,rfl⟩
  intro e short h
  exact Nat.find_min ex short ((shift_forces (mod.of_dvd (Nat.pow_dvd_pow _ short.le))).mpr h)

theorem first_eq {P : ℕ → Prop} {a b : End} (ha : First P a) (hb : First P b)
    (same : a.2 ≡ b.2 [MOD 2^min a.1 b.1]) : a=b := by
  have w : a.1 = b.1 := by
    rcases lt_trichotomy a.1 b.1 with h|h|h
    · rw [min_eq_left h.le] at same
      exact (hb.2.2 _ h ((shift_forces same).mp ha.2.1)).elim
    · exact h
    · rw [min_eq_right h.le] at same
      exact (ha.2.2 _ h ((shift_forces same).mpr hb.2.1)).elim
  refine Prod.ext w ?_
  rw [min_eq_left w.le] at same
  have ht := hb.1
  rw [←w] at ht
  exact (Nat.mod_eq_of_lt ha.1).symm.trans (Eq.trans same (Nat.mod_eq_of_lt ht))

theorem first_unique {P : ℕ → Prop} {a b : End} {n : ℕ} (ha : First P a) (hb : First P b)
    (fa : Fits a n) (fb : Fits b n) : a=b := by
  apply first_eq ha hb
  unfold Fits at fa fb
  change a.2 % _ = b.2 % _
  rw [←fa,←fb,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (min_le_left _ _)),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (min_le_right _ _))]

-- A person holding n can decide how far they must read before saying yes.
theorem earned_iff {P : ℕ → Prop} {a : End} {n : ℕ} (ha : First P a)
    (fit : Fits a n) (d : ℕ) : Forces P d n ↔ a.1 ≤ d := by
  have same : a.2 ≡ n [MOD 2^a.1] := by
    change a.2 % _ = n % _
    rw [Nat.mod_eq_of_lt ha.1,fit]
  constructor
  · intro h
    by_contra! lt
    exact ha.2.2 _ lt ((shift_forces (same.of_dvd (Nat.pow_dvd_pow _ lt.le))).mpr h)
  · intro le z h
    exact ha.2.1 _ (same.trans (h.of_dvd (Nat.pow_dvd_pow _ le)))

theorem least_book {P : ℕ → Prop} {D : ℕ} {s : Finset End} (other : Exact P s) :
    (book P D).card ≤ s.card := by
  have pick (a : End) : ∃ b : End, a ∈ book P D → b ∈ s ∧ Fits b a.2 := by
    by_cases h : a ∈ book P D
    · obtain ⟨b,hb,fit⟩ := (other a.2).mp (mem_book.mp h).2.holds
      exact ⟨b,fun _ => ⟨hb,fit⟩⟩
    · exact ⟨a,fun e => (h e).elim⟩
  choose f hf using pick
  apply card_le_card_of_injOn f (fun a ha => (hf a ha).1)
  intro a ha b hb e
  have aa := (mem_book.mp ha).2
  have bb := (mem_book.mp hb).2
  have fa := hf a ha
  have fb := hf b hb
  rw [←e] at fb
  have forces : Forces P (f a).1 a.2 := by
    intro z hz
    exact (other z).mpr ⟨f a,fa.1,Eq.trans hz.symm fa.2⟩
  have le := (earned_iff aa (show Fits a a.2 from Nat.mod_eq_of_lt aa.1) _).mp forces
  have same : a.2 ≡ b.2 [MOD 2^(f a).1] := Eq.trans fa.2 (Eq.symm fb.2)
  exact first_eq aa bb (same.of_dvd (Nat.pow_dvd_pow _ ((min_le_left _ _).trans le)))

end Window.Cover
