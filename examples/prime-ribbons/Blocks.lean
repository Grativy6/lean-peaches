import Pairs

/-! A reader can keep every area from every fixed planar coding
of the two primes and still lose one independent bit per block. -/
namespace PrimeRibbon
open CleanPeaches.CorpusReceipt

def blocks : List Bool → List ℕ
  | [] => []
  | b :: bs => source36 b ++ blocks bs

theorem blocks_inj : Function.Injective blocks := by
  intro a b
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact fun _ => rfl
    | cons b bs => cases b <;> simp [blocks,source36]
  | cons a as ih =>
    cases b with
    | nil => cases a <;> simp [blocks,source36]
    | cons b bs => cases a <;> cases b <;> simp [blocks,source36] <;> exact fun e => ih e

theorem blocks_prod (bits : List Bool) : (blocks bits).prod = 36^bits.length := by
  induction bits with
  | nil => simp [blocks]
  | cons b bs ih =>
    simp only [blocks,List.prod_append,ih,List.length_cons,pow_succ]
    cases b <;> norm_num [source36] <;> ring

theorem blocks_prime (bits : List Bool) : ∀ i ∈ blocks bits, i=2 ∨ i=3 := by
  induction bits with
  | nil => simp [blocks]
  | cons b bs ih =>
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · cases b <;> simp [source36] at h <;> tauto
    exact ih i h

theorem fold_same (a b : List Bool) (h : a.length=b.length) (c : Counts) :
    (blocks a).foldl countStep c = (blocks b).foldl countStep c := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all
  | cons i a ih =>
    cases b with
    | nil => simp at h
    | cons j b =>
      have same : (source36 i).foldl countStep c = (source36 j).foldl countStep c := by
        cases i <;> cases j <;> simp [source36,countStep] <;> omega
      simp only [blocks,List.foldl_append,same]
      exact ih b (by simpa using h) _

abbrev Choices (k : ℕ) := Fin k → Bool

def history {k : ℕ} (x : Choices k) := 2 :: blocks (List.ofFn x)

theorem histories {k : ℕ} : Function.Injective (@history k) := by
  intro a b eq
  exact List.ofFn_injective (blocks_inj (List.cons.inj eq).2)

theorem product {k : ℕ} (x : Choices k) : (history x).prod = 2*36^k := by
  simp only [history,List.prod_cons,blocks_prod,List.length_ofFn]

/-- Every conceivable fixed choice of planar directions and lengths,
plus product and first factor. Subtraction of a shared reference
area is already a function of this record on each family. -/
noncomputable def allViews {k : ℕ} (x : Choices k) :=
  ((history x).prod,(history x).head?,fun f => traceArea f (history x))

theorem indistinguishable {k : ℕ} (x y : Choices k) : allViews x=allViews y := by
  have prime (z : Choices k) : ∀ i ∈ history z, i=2 ∨ i=3 := by
    intro i hi
    rcases List.mem_cons.mp hi with h|h
    · exact Or.inl h
    exact blocks_prime _ i h
  unfold allViews
  rw [product,product]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext f
  apply same_census f _ _ (prime x) (prime y)
  exact fold_same _ _ (by simp) (countStep ⟨0,0,0⟩ 2)

theorem exact_bits (k m : ℕ) :
    (∃ r : Choices k → Fin (2^m), Decodes allViews history r) ↔ k ≤ m := by
  have count : Fintype.card (Choices k)=2^k := by simp [Choices]
  constructor
  · rintro ⟨r,ok⟩
    have inj : Function.Injective r := by
      intro x y h
      exact histories ((decodes_iff ..).mp ok x y (indistinguishable x y) h)
    have a := Fintype.card_le_of_injective r inj
    rw [count,Fintype.card_fin] at a
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
  intro km
  have sz : Fintype.card (Choices k) ≤ Fintype.card (Fin (2^m)) := by
    rw [count,Fintype.card_fin]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr km
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le sz
  exact ⟨r,(decodes_iff ..).mpr fun _ _ _ h => congrArg history (r.injective h)⟩

end PrimeRibbon
