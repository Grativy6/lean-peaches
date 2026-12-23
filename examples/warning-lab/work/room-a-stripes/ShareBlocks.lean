import LossWords

noncomputable section
namespace Stripes.Share
open Density Frequency Finset Run Seeds Deep Reflection Window.Settling
open Window.Roots (places)
open scoped Classical

variable {A a n b x y k l z e m q i j r u v t d p D X N : ℕ}

/-- An entry bounds the support by b mod 2^e. Its weight counts
    certified allowances on the 83-bit grid inside that support. -/
structure Entry where
  b : ℕ
  e : ℕ
  weight : ℕ

def Good (z : Entry) : Prop :=
  ∃ S, Covers z.b z.e 83 S ∧ S.card=z.weight

def full (b e : ℕ) := Entry.mk b e (2^(83-e))

def tag (z : Stripes.Row) := full z.b z.bits

theorem full_word (ok : b < 2^e) (le : e ≤ 83)
    (cost : ∀ k, k%2^e=b → (places k).card+2 ≤ k) : Good (full b e) := by
  have close : Covers b e 83 (extensions 83 e b) := by
    refine ⟨le,fun _ h => mem_range.mp (mem_filter.mp h).1,fun k h => ?_⟩
    have word := (mem_filter.mp h).2
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le)] at word
    exact ⟨word,cost _ word⟩
  exact ⟨_,close,extension_count ok le⟩

theorem row_good (z : Stripes.Row) (valid : z.valid)
    (short : z.b < 2^z.bits ∧ z.bits ≤ 83) : Good (tag z) := by
  rw [Stripes.Row.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  apply full_word short.1 short.2
  intro k rem
  exact places_of_gap ((lost_at (class_split valid.2 rem)).trans (along _ _ _ valid.1))

def clean (w : Entry) :=
  decide (5 ≤ w.e ∧ w.e ≤ 83 ∧ w.b < 2^w.e ∧ w.b%32≠14 ∧ w.b%32≠27)

def separate (w z : Entry) :=
  w.b%2^(min w.e z.e) != z.b%2^(min w.e z.e)

def apart : List Entry → Bool
  | [] => true
  | z::zs => zs.all (separate z) && apart zs

def amount (zs : List Entry) := (zs.map Entry.weight).sum

theorem compatible {w z : Entry} (cut : separate w z)
    (l : k%2^w.e=w.b) (h : k%2^z.e=z.b) : False := by
  have eq : w.b%2^(min w.e z.e)=z.b%2^(min w.e z.e) := by
    rw [← l,← h,Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (min_le_left _ _)),
      Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (min_le_right _ _))]
  simp [separate,eq] at cut

/-- Combine disjoint supports. The full 83-bit period is never
    expanded in a computational proof. -/
theorem pack {zs : List Entry} (ok : ∀ z ∈ zs, Good z) (sep : apart zs) :
    ∃ S : Finset ℕ, S.card=amount zs ∧ (∀ i ∈ S, i < 2^83) ∧
      ∀ k, k%2^83 ∈ S → (places k).card+2 ≤ k ∧ ∃ z ∈ zs, k%2^z.e=z.b := by
  induction zs with
  | nil => exact ⟨∅,by simp [amount],by simp,by simp⟩
  | cons z zs ih =>
    rw [apart,Bool.and_eq_true,List.all_eq_true] at sep
    obtain ⟨T,test,value⟩ := ok z (by simp)
    obtain ⟨S,size,bound,hits⟩ := ih (fun i h => ok i (by simp [h])) sep.2
    have dis : Disjoint T S := by
      apply disjoint_left.mpr
      intro i left right
      have lt := test.small i left
      have l := (test.sound i (by rwa [Nat.mod_eq_of_lt lt])).1
      obtain ⟨j,mem,r⟩ := (hits i (by rwa [Nat.mod_eq_of_lt lt])).2
      exact compatible (sep.1 j mem) l r
    refine ⟨T ∪ S,?_,?_,?_⟩
    · rw [card_union_of_disjoint dis,value,size]
      simp [amount]
    · exact fun i mem => (mem_union.mp mem).elim (test.small i) (bound i)
    intro k h
    rcases mem_union.mp h with m|m
    · have hit := test.sound k m
      exact ⟨hit.2,z,by simp,hit.1⟩
    obtain ⟨paid,i,member,rem⟩ := hits k m
    exact ⟨paid,i,by simp [member],rem⟩

end Stripes.Share
