import RunIrrational
import RootDensity

noncomputable section
namespace Stripes.RunMass
open Finset Reflection Run
open scoped Classical
open Window.Settling (cleared)

variable {X Y e n p d k N : ℕ} {S : Finset ℕ} {i j : Index}

def before (X e : ℕ) (S : Finset ℕ) := (range X).filter (fun k => k%2^e ∈ S)

theorem period (whole : ∀ u ∈ S, u < 2^e) (m : ℕ) :
    (before (2^e*m) e S).card=m*S.card := by
  have once : (range (2^e)).filter (fun k => k%2^e ∈ S)=S := by
    ext k
    rw [mem_filter,mem_range]
    constructor
    · rintro ⟨low,mem⟩
      rwa [Nat.mod_eq_of_lt low] at mem
    · intro mem
      exact ⟨whole _ mem,by rwa [Nat.mod_eq_of_lt (whole _ mem)]⟩
  induction m with
  | zero => simp [before]
  | succ m ih =>
    rw [before,card_filter,Nat.mul_succ,sum_range_add,Nat.succ_mul,← ih,before,card_filter]
    simp only [Nat.mul_add_mod,add_right_inj]
    rw [← card_filter,once]

theorem more_words (small : X ≤ Y) :
    (before X e S).card ≤ (before Y e S).card :=
  card_le_card (filter_subset_filter _ (range_mono small))

theorem error (whole : ∀ u ∈ S, u < 2^e) (X : ℕ) :
    |((before X e S).card:ℝ)-X*((S.card:ℝ)/2^e)| ≤ S.card := by
  let m := X/2^e
  have left : 2^e*m ≤ X := by rw [mul_comm];exact Nat.div_mul_le_self _ _
  have right : X ≤ 2^e*(m+1) := (Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)).le
  have low := more_words (e:=e) (S:=S) left
  have high := more_words (e:=e) (S:=S) right
  rw [period whole] at low high
  have l : (m:ℝ) ≤ X/(2:ℝ)^e :=
    (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];exact_mod_cast left)
  have r : (X:ℝ)/2^e ≤ m+1 :=
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm];exact_mod_cast right)
  have K : (0:ℝ) ≤ S.card := by positivity
  have lower : (m:ℝ)*S.card ≤ (before X e S).card := by exact_mod_cast low
  have upper : ((before X e S).card:ℝ) ≤ (m+1:ℝ)*S.card := by exact_mod_cast high
  rw [show (X:ℝ)*(S.card/2^e)=(X:ℝ)/2^e*S.card by ring,abs_sub_le_iff]
  constructor <;> linarith only [lower,upper,mul_le_mul_of_nonneg_right l K,
    mul_le_mul_of_nonneg_right r K]

def block (X : ℕ) (i : Index) :=
  before X (exponent i) (losing (address i.fst i.snd) (exponent i))

theorem local_error (mem : i ∈ indices N) (X : ℕ) :
    |((block X i).card:ℝ)-X*term i.fst i.snd| ≤ 6 := by
  have upper : (rate i.fst i.snd:ℝ) ≤ 6 := by exact_mod_cast small_rate mem
  exact (error (e:=exponent i) (S:=losing (address i.fst i.snd) (exponent i))
    (fun _ h => mem_range.mp (mem_filter.mp h).1) X).trans upper

theorem inside_bound (mem : i ∈ indices N) :
    address i.fst i.snd < 2^exponent i := by
  obtain ⟨_,lo,hi⟩ := inside mem
  obtain ⟨_,_,_,row⟩ := at_depth lo hi
  exact row.lo

theorem no_overlap (X N : ℕ) : (indices N : Set Index).PairwiseDisjoint (block X) := by
  intro i hi j hj diff
  obtain ⟨_,ip,ni⟩ := inside hi
  obtain ⟨_,jp,nj⟩ := inside hj
  have left := address_shape ip ni
  have right := address_shape jp nj
  have ne : address i.fst i.snd ≠ address j.fst j.snd := by
    intro eq
    rw [eq] at left
    have same := Locator.lengths left right
    exact diff (Sigma.ext same.1 (heq_of_eq same.2))
  apply disjoint_left.mpr
  intro x l r
  exact Locator.distinct_words left right ne (inside_bound hi) (inside_bound hj) x
    ⟨(mem_filter.mp l).2,(mem_filter.mp r).2⟩

end Stripes.RunMass
