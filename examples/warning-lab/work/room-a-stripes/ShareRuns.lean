import ShareBlocks

noncomputable section
namespace Stripes.Share
open Density Frequency Finset Run Seeds Deep Reflection Window.Settling
open Window.Roots (places)
open scoped Classical

variable {A a n b x y k l z e m q i j r u v t d p D X N : ℕ}

open Stripes.Continue

def immediate (d x : ℕ) :=
  extensions 83 (d-2) (x%2^(d-2)) \ extensions 83 d x

def branch (x d t c : ℕ) :=
  Entry.mk (x%2^(d-2)) (d-2) (3*2^(83-d)+2^(83-(d+2*t))*c)

theorem three (short : x < 2^d) (past : 4 ≤ d) (le : d ≤ 83) :
    (immediate d x).card=3*2^(83-d) := by
  have sub : extensions 83 d x ⊆ extensions 83 (d-2) (x%2^(d-2)) := by
    intro i h
    obtain ⟨lt,rem⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨lt,by rw [← Nat.mod_mod_of_dvd i (pow_dvd_pow 2 (Nat.sub_le d 2)),rem]⟩
  rw [immediate,card_sdiff_of_subset sub,
    extension_count (Nat.mod_lt x (Nat.two_pow_pos (d-2))) (by omega),extension_count short le,
    show 83-(d-2)=83-d+2 by omega,pow_add]
  omega

theorem three_valid (tr : Transfer x a n p d) (short : x < 2^d) (le : d ≤ 83) :
    Covers (x%2^(d-2)) (d-2) 83 (immediate d x) := by
  have old := tr.terms.1
  refine ⟨by omega,fun i h => mem_range.mp (mem_filter.mp (mem_sdiff.mp h).1).1,?_⟩
  intro k member
  obtain ⟨yes,no⟩ := mem_sdiff.mp member
  obtain ⟨lt,rem⟩ := mem_filter.mp yes
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : d-2 ≤ 83))] at rem
  have apart : k%2^d≠x := fun h => no (mem_filter.mpr
    ⟨lt,by rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le),h]⟩)
  have parity := parity_of_mod (by omega : 1 ≤ d-2) rem
  have test := tr.shape.named tr.seed.1 short tr.triple parity
  refine ⟨rem,Run.local_cost tr.seed.1 ?_⟩
  rw [test.2.2 d tr.seed.1,ite_eq_left ⟨rfl,rem,apart⟩]

theorem from_watch (tr : Transfer x a n p d) (short : x < 2^d)
    (wide : d+2*t ≤ 83) (cap : baseOrder d p+3*(1+t)<2^d)
    (qty : Deep.count x a d 1 1 t .lost=N) :
    Good (branch x d t N) := by
  have old := tr.terms.1
  have le : d ≤ 83 := by omega
  obtain ⟨initial,_⟩ := words_spec tr short (reach_of_lt tr cap)
  obtain ⟨later,size⟩ := initial.expand wide
  rw [words_count,qty] at size
  have direct := three_valid tr short le
  have apart : Disjoint (immediate d x) (RunMass.before (2^83) (d+2*t) (Deep.words x a d t)) := by
    apply disjoint_left.mpr
    intro i l r
    have lt := later.small i r
    have high := (later.sound i (by rwa [Nat.mod_eq_of_lt lt])).1
    exact (mem_sdiff.mp l).2 (mem_filter.mpr ⟨mem_range.mpr lt,high⟩)
  have base : Covers (x%2^(d-2)) (d-2) 83
      (RunMass.before (2^83) (d+2*t) (Deep.words x a d t)) := by
    refine ⟨by omega,later.small,fun k h => ?_⟩
    obtain ⟨hit,paid⟩ := later.sound k h
    exact ⟨by rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (Nat.sub_le d 2)),hit],paid⟩
  refine ⟨_,direct.join base,?_⟩
  rw [card_union_of_disjoint apart,three short (by omega) le,size]
  rfl

theorem single (tr : Transfer x a n p d) (small : x < 2^d) (limit : d+2 ≤ 83) :
    Good (branch x d 1 2) := by
  have old := tr.terms.1
  have cap : baseOrder d p+3*(1+1) < 2^d := by
    have grows (j : ℕ) (past : 7 ≤ j) : 2*j+6 < 2^j := by
      induction j,past using Nat.le_induction with
      | base => decide
      | succ i _ ih => rw [pow_succ];omega
    have h := grows d old
    unfold baseOrder
    omega
  apply from_watch tr small limit cap
  have start := Deep.initial tr x rfl
  have reach := reach_of_lt tr cap
  rw [← losses]
  by_cases stop : stops x a d p (2^d-1) 1 1
  · rw [halt_count start reach stop]
    rfl
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := grow_count start reach stop
  rw [eq,empty_count,empty_count]
  rfl

def fast (d t x : ℕ) := branch x d t (3*4^(t-1))
def slow (d t x : ℕ) := branch x d t ((11*4^t-32)/12)

theorem two (first : Transfer x a n p d) (second : Transfer y a n p d)
    (lo : x < 2^d) (hi : y < 2^d) (wide : d+2*t ≤ 83)
    (cap : baseOrder d p+3*(1+t)<2^d) (pos : 1 ≤ t)
    (pair : TwoSides x y a d t) :
    Good (fast d t x) ∧ Good (slow d t y) := by
  obtain ⟨_,left,_,right⟩ := pair
  have rule : 4^t=4^(t-1)*4 := by rw [← pow_succ,Nat.sub_add_cancel pos]
  exact ⟨from_watch first lo wide cap (by omega),from_watch second hi wide cap (by omega)⟩

end Stripes.Share
