import EarlyDivision
import OrdinaryWords

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Density Frequency Moments Reflection Finset

variable {a n p d m N k l x y z q i j u v e t g w : ℕ}

open scoped Classical
open Window.Roots (places)

/-- Whole allowance classes witnessing at least two missing roots. -/
structure Covers (b d e : ℕ) (S : Finset ℕ) : Prop where
  fits : d ≤ e
  small : ∀ i ∈ S, i < 2^e
  sound : ∀ k, k%2^e ∈ S → k%2^d=b ∧ (places k).card+2 ≤ k

variable {b r s : ℕ} {S T : Finset ℕ}

def exceeds (b d r s : ℕ) :=
  ∃ e S, Covers b d e S ∧ r*2^(e-d) < s*S.card

def words (x a d t : ℕ) :=
  ((range (4^t)).filter
    (fun i => watch (extend x d i) a d 1 1 t=.lost)).image (extend x d)

theorem words_count (x a d t : ℕ) :
    (words x a d t).card=count x a d 1 1 t .lost := by
  rw [words,card_image_of_injective,count,show widthAt d 1=d by simp [widthAt]]
  intro i j h
  exact Nat.mul_left_cancel (Nat.two_pow_pos _) (Nat.add_left_cancel h)

theorem words_spec (tr : Transfer x a n p d) (low : x < 2^d) (r : Reach d p (1+t) N) :
    Covers x d (d+2*t) (words x a d t) ∧
      ∀ k, k%2^(d+2*t) ∈ words x a d t → watch k a d 1 1 t=.lost := by
  have bound (i : ℕ) (lt : i < 4^t) : extend x d i < 2^(d+2*t) := by
    have le := Nat.mul_le_mul_left (2^d) lt
    rw [Nat.mul_succ] at le
    rw [extend,Nat.mod_eq_of_lt low,pow_add,pow_mul,show 2^2=4 by decide]
    omega
  have prove (k : ℕ) (mem : k%2^(d+2*t) ∈ words x a d t) :
      k%2^d=x ∧ watch k a d 1 1 t=.lost := by
    obtain ⟨i,ok,eq⟩ := mem_image.mp mem
    obtain ⟨lt,hit⟩ := mem_filter.mp ok
    have lowEq : k%2^d=x := by
      rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (Nat.le_add_right d (2*t))),
        ← eq,stays,Nat.mod_eq_of_lt low]
    have b := initial tr _ (stays x d i)
    have same : k%2^(widthAt d (1+t))=extend x d i%2^(widthAt d (1+t)) := by
      rw [show widthAt d (1+t)=d+2*t by unfold widthAt;omega,
        Nat.mod_eq_of_lt (bound i (mem_range.mp lt)),eq]
    exact ⟨lowEq,(b.agree r same).trans hit⟩
  refine ⟨⟨by omega,?_,?_⟩,fun k h => (prove k h).2⟩
  · intro i hi
    obtain ⟨j,ok,rfl⟩ := mem_image.mp hi
    exact bound j (mem_range.mp (mem_filter.mp ok).1)
  · intro k mem
    obtain ⟨h,hit⟩ := prove k mem
    have now := initial tr k (by rw [show widthAt d 1=d by simp [widthAt],h,Nat.mod_eq_of_lt low])
    exact ⟨h,now.missing hit⟩

theorem Covers.join (left : Covers b d e S) (right : Covers b d e T) :
    Covers b d e (S ∪ T) :=
  ⟨left.fits,fun i h => (mem_union.mp h).elim (left.small i) (right.small i),
    fun k h => (mem_union.mp h).elim (left.sound k) (right.sound k)⟩

theorem Covers.expand (one : Covers b d e S) (le : e ≤ q) :
    Covers b d q (RunMass.before (2^q) e S) ∧
    (RunMass.before (2^q) e S).card=2^(q-e)*S.card := by
  refine ⟨⟨one.fits.trans le,fun i hi => mem_range.mp (mem_filter.mp hi).1,?_⟩,?_⟩
  · intro k h
    have := (mem_filter.mp h).2
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le)] at this
    exact one.sound k this
  · rw [show 2^q=2^e*2^(q-e) by rw [← pow_add,Nat.add_sub_of_le le]]
    exact RunMass.period one.small _

end Stripes.Deep
