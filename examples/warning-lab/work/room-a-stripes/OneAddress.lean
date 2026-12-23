import NegativeRow

noncomputable section
namespace Stripes.Locator
open Center Run Frequency Seeds Finset
open Window.Settling (cleared)

variable {a n p k d : ℕ}

theorem separated (g : Shape a n p)
    (size : Exact (w k 2:ℚ) ((p:ℤ)-1)) :
    Exact (value p k-moment a k 1) ((n:ℤ)-p-1) := by
  let s := (range (k+1)).erase a
  have large : 2 ≤ k := by
    by_contra! small
    exact size.ne (by simp [w,Nat.choose_eq_zero_of_lt small])
  have two : 2 ∈ s := mem_erase.mpr ⟨by have := g.size;omega,mem_range_succ_iff.mpr large⟩
  have shift :
      value p k-moment a k 1 =
        (∑ i ∈ s, ((w k i:ℚ)/(offset p-i)-(w k i:ℚ)/((a:ℚ)-i)))+
          (w k a:ℚ)/(offset p-a) := by
    have all : value p k=(∑ i ∈ s, (w k i:ℚ)/(offset p-i))+(w k a:ℚ)/(offset p-a) := by
      by_cases le : a ≤ k
      · exact (sum_erase_add _ _ (mem_range_succ_iff.mpr le)).symm
      have out : a ∉ range (k+1) := by rw [mem_range];omega
      rw [show w k a=0 by simp [w,Nat.choose_eq_zero_of_lt (by omega : k<a)]]
      simp [value,s,out]
    rw [all,sum_sub_distrib]
    simp only [s,moment,pow_one]
    ring
  rw [shift,← add_sum_erase _ _ two,add_assoc]
  apply (special_change g size).add
  have gap := g.gap
  have endTerm : High ((w k a:ℚ)/(offset p-a)) ((n:ℤ)-2) := by
    by_cases le : a ≤ k
    · exact missing_term g le
    · simp [w,High,Nat.choose_eq_zero_of_lt (by omega : k<a)]
  refine High.add ?_ (endTerm.of_le (by omega))
  apply High.sum
  intro i mem
  obtain ⟨diff,other⟩ := mem_erase.mp mem
  obtain ⟨out,lt⟩ := mem_erase.mp other
  exact (regular_change g (mem_range_succ_iff.mp lt) out diff).of_le (by omega)

/-- One rational number at the negative argument 2-2^p determines
    the length of any qualifying address. It is nonzero at a seed. -/
theorem read_length (g : Shape a n p) (hit : Seed k a d) :
    Exact (value p k) ((n:ℤ)-p-1) := by
  obtain ⟨_,_,high⟩ := (g.criterion hit.1).mp hit
  have cost := (g.forced_bit (Nat.mod_lt k (by decide : 0<2)) rfl
    (high.of_le (g.restrictions k).1)).2
  have room : (n:ℤ)-p-1+1 ≤ target k a p := by
    have := g.mature k
    unfold target level at *
    omega
  simpa using (separated g cost).add (high.of_le room)

def gap (k : ℕ) := (k-k%2).factorization 2+2
def length (k : ℕ) := (padicValRat 2 (value (gap k) k)+(gap k:ℤ)+1).toNat
def place (k : ℕ) := address (length k) (gap k)
def step (k : ℕ) := Run.level k (place k) (gap k)

theorem locate (g : Shape a n p) (hit : Seed k a d) :
    gap k=p ∧ length k=n ∧ place k=a ∧ step k=d := by
  have old : 4 ≤ d := by have := g.gap;have := g.length;have := g.depth_bound hit.1;omega
  obtain ⟨lvl,base⟩ := g.position (Seeds.locate old hit)
  have bottom : gap k=p := by unfold gap;have := g.gap;omega
  have top : length k=n := by rw [length,bottom,(read_length g hit).eq];omega
  have found : place k=a := by rw [place,top,bottom,address];have := g.form;omega
  exact ⟨bottom,top,found,by rw [step,found,bottom,lvl]⟩

theorem unique {a' n' p' d' : ℕ} (g : Shape a n p) (first : Seed k a d)
    (h : Shape a' n' p') (other : Seed k a' d') :
    p=p' ∧ n=n' ∧ a=a' ∧ d=d' := by
  have := locate g first
  have := locate h other
  omega

theorem necessary (g : Shape a n p) (lo : a < 2^d) (drop : 0 < loss (cleared k) a d) :
    Seed k a d ∧ loss (cleared k) a d=2 := by
  have old : 4 ≤ d := by have := g.gap;have := g.length;have := g.depth_bound lo;omega
  have hit : Seed k a d := by
    by_contra bad
    rw [(last_two le_rfl lo old (g.cap lo k) bad).2.2] at drop
    omega
  rcases (fork old hit).2 with yes|no
  · exact ⟨hit,yes.2⟩
  · exact False.elim (drop.ne' no.2.2)

theorem family_limit {a' n' p' d' : ℕ}
    (g : Shape a n p) (low : a < 2^d) (drop : 0 < loss (cleared k) a d)
    (h : Shape a' n' p') (small : a' < 2^d') (more : 0 < loss (cleared k) a' d') :
    a=a' ∧ d=d' :=
  (unique g (necessary g low drop).1 h (necessary h small more).1).2.2

end Stripes.Locator
