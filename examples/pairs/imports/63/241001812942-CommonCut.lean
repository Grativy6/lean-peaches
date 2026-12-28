import FixedInterpolation
import OuterCoefficient

noncomputable section
namespace OneCut
open Stripes.Fixed Stripes.Center Stripes.SquareTest Finset Polynomial

abbrev Table := ℕ → ℕ → Bool
def Meet (n : ℕ) (a : Table) := ∃ k, ∀ i ≤ n, a k i = true

def Rising (h : ℕ → ℕ) := ∀ i j, i < j → h i < h j

def Covers (n : ℕ) (h : ℕ → ℕ) (a : Table) (P : ℕ → ℚ[X]) :=
  (∀ k, (P k).natDegree ≤ n) ∧
  (∀ k i, i ≤ n → a k i = true → reads (P k) n (h i))

def Forces (n : ℕ) (h : ℕ → ℕ) (a : Table) :=
  ∀ P, Covers n h a P → ∃ k, High ((P k).coeff n) 0

variable {n j : ℕ} {h : ℕ → ℕ} {a : Table}

theorem common (inc : Rising h) (same : Meet n a) : Forces n h a := by
  rintro P ⟨degree,ok⟩
  obtain ⟨k,all⟩ := same
  have mono : StrictMono h := fun i j hij => inc i j hij
  let entries := (range (n+1)).image h
  have many : n < entries.card := by
    rw [show entries=(range (n+1)).image h from rfl,
      card_image_of_injective _ mono.injective,card_range]
    omega
  refine ⟨k,top_integral (degree k) many ?_⟩
  intro v hv
  obtain ⟨i,mem,rfl⟩ := mem_image.mp hv
  exact ok k i (mem_range_succ_iff.mp mem) (all i (mem_range_succ_iff.mp mem))

def counter (h : ℕ → ℕ) (n j : ℕ) : ℚ[X] :=
  C (1/2 : ℚ) * ∏ i ∈ (range (n+1)).erase j, (X - C ((2:ℚ)^(h i)))

theorem escape (h : ℕ → ℕ) (miss : j ≤ n) :
    (counter h n j).natDegree ≤ n ∧ ¬ High ((counter h n j).coeff n) 0 ∧
    ∀ i ≤ n, i ≠ j → reads (counter h n j) n (h i) := by
  let f := fun i => X - C ((2:ℚ)^(h i))
  let I := (range (n+1)).erase j
  have size : I.card=n := by
    simp only [I,card_erase_of_mem (mem_range_succ_iff.mpr miss),card_range]
    omega
  have monic (i : ℕ) (_ : i ∈ I) : (f i).Monic := monic_X_sub_C _
  have degree : (∏ i ∈ I, f i).natDegree=n := by
    rw [natDegree_prod_of_monic I f monic]
    simp only [f,natDegree_X_sub_C,sum_const,size,smul_eq_mul,mul_one]
  refine ⟨(natDegree_C_mul_le _ _).trans degree.le,?_,?_⟩
  · have head := (monic_prod_of_monic I f monic).coeff_natDegree
    rw [degree] at head
    change ¬High ((C (1/2:ℚ) * ∏ i ∈ I, f i).coeff n) 0
    rw [coeff_C_mul,head,mul_one]
    have one : Exact (1:ℚ) 0 := by simpa using exact_two 0
    have two : Exact (2:ℚ) 1 := by simpa using exact_two 1
    intro ok
    have := (one.div two).le ok
    omega
  · intro i hi ne
    refine ⟨_,exact_two (h i),Or.inl ?_⟩
    rw [counter,eval_mul,eval_prod]
    have inside : i ∈ (range (n+1)).erase j :=
      mem_erase.mpr ⟨ne,mem_range_succ_iff.mpr hi⟩
    rw [prod_eq_zero inside (by simp),mul_zero]

theorem necessary (force : Forces n h a) : Meet n a := by
  by_contra no
  have miss (k : ℕ) : ∃ j ≤ n, a k j ≠ true := by
    by_contra! every
    exact no ⟨k,every⟩
  choose j hj skipped using miss
  have ok : Covers n h a (fun k => counter h n (j k)) := by
    refine ⟨fun k => (escape h (hj k)).1,?_⟩
    intro k i low seen
    exact (escape h (hj k)).2.2 i low (fun eq => skipped k (eq ▸ seen))
  obtain ⟨k,paid⟩ := force _ ok
  exact (escape h (hj k)).2.1 paid

def omitOne (n k i : ℕ) : Bool := decide (i ≠ k%(n+1))

theorem quorum (n : ℕ) : ¬ Meet n (omitOne n) := by
  rintro ⟨k,all⟩
  have := all (k%(n+1)) (Nat.le_of_lt_succ (Nat.mod_lt k (by omega)))
  simp [omitOne] at this

theorem repeated (n : ℕ) (j : ℕ) (hj : j ≤ n) (start : ℕ) :
    ∃ k ≥ start, ∀ i ≤ n, i ≠ j → omitOne n k i = true := by
  let k := start*(n+1)+j
  have rem : k%(n+1)=j := by simp [k,hj]
  have hi := Nat.mul_le_mul_left start (show 1≤n+1 by omega)
  exact ⟨k,by unfold k;omega,fun i _ ne => by simp [omitOne,rem,ne]⟩

end OneCut
