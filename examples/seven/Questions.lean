import Silent

/-! Honest membership answers about a source that has lost one interval.
The terminal function uses at most three queries per path, four in total. -/
namespace Seven
open Finset BinarySlices.Ticket

def readBack (m : ℕ) (r : Finset ℕ) : Model :=
  if 1 ∈ r then
    if m ∈ r then 2 else if 3*m+1 ∈ r then 2 else 1
  else if 4*m ∈ r then (if 3*m+1 ∈ r then 2 else 1) else 0

theorem priceA (m : ℕ) : price m 0 = 4*m-2 := by simp [price,left]
theorem priceB (m : ℕ) : price m 1 = 2*m := by norm_num [price,left]; omega

theorem priceCrossover (m : ℕ) (hm : 2 ≤ m) (e : ℕ) :
    (∃ r, stretch e (row m 1) r ∧ stretch e (row m 2) r) ↔ 2*m ≤ e := by
  rw [collision hm (i:=1) (j:=2) (by norm_num [left];omega),priceB]

theorem three {m e : ℕ} (hm : 2 ≤ m) (small : e < 2*m) {i : Model}
    {r : Finset ℕ} (h : stretch e (row m i) r) : readBack m r = i := by
  have ext0 {j : Model} (hj : 1 < left m j) (k : stretch e (row m j) r) :
      1 ∈ r ∨ 4*m ∈ r := by
    by_contra! absent
    have b := no_pair hm (i:=0) (j:=j) hj k absent.1 (by simpa [right,left] using absent.2)
    rw [priceA] at b
    omega
  fin_cases i
  · have a : 1 ∉ r := fun z => (present.mp (h.1.1 z)).2.1 rfl
    have b : 4*m ∉ r := fun z => (present.mp (h.1.1 z)).2.2 (by simp [right,left])
    simp [readBack,a,b]
  · have a : m ∉ r := fun z => (present.mp (h.1.1 z)).2.1 rfl
    have b : 3*m+1 ∉ r := fun z =>
      (present.mp (h.1.1 z)).2.2 (by norm_num [right,left]; omega)
    rcases ext0 (j:=1) hm h with z|z <;> simp [readBack,a,b,z]
  have alt := ext0 (j:=2) (by norm_num [left];omega) h
  have pair : m ∈ r ∨ 3*m+1 ∈ r := by
    by_contra! absent
    have b := no_pair hm (i:=1) (j:=2) (by norm_num [left]; omega) h absent.1
      (by convert absent.2 using 2; norm_num [right,left]; omega)
    rw [priceB] at b
    omega
  by_cases x : 1 ∈ r
  · rcases pair with y|y <;> simp [readBack,x,y]
  have y : 3*m+1 ∈ r := by
    by_contra bad
    have inRow : ∀ z ∈ ({1,m,3*m+1} : Finset ℕ), z ∈ row m 2 := by
      intro z hz
      simp at hz
      rw [present]
      norm_num [right,left]
      omega
    exact h.2 1 (3*m+1) (mem_sdiff.mpr ⟨inRow _ (by simp),x⟩)
      (mem_sdiff.mpr ⟨inRow _ (by simp),bad⟩) m (inRow _ (by simp))
        (by omega) (by omega) (pair.resolve_right bad)
  simp [readBack,x,y,alt.resolve_left x]

theorem single {e : ℕ} (he : 1 ≤ e) (s : Finset ℕ) (x : ℕ) : stretch e s (s.erase x) := by
  have sub : s \ s.erase x ⊆ {x} := by
    intro t ht
    simp at ht ⊢
    tauto
  refine ⟨⟨erase_subset _ _,(card_le_card sub).trans (by simpa using he)⟩,?_⟩
  intro a b ha hb t _ l u h
  have p := mem_singleton.mp (sub ha)
  have q := mem_singleton.mp (sub hb)
  have ne := (mem_erase.mp h).1
  omega

def answer (r : Finset ℕ) (x : ℕ) := decide (x ∈ r)

theorem two_fail {m e : ℕ} (he : 1 ≤ e) (x : ℕ) (next : Bool → ℕ)
    (out : Bool → Bool → Model) :
    ¬ ∀ i r, stretch e (row m i) r → out (answer r x) (answer r (next (answer r x))) = i := by
  intro ok
  have all (i : Model) : i = out false false ∨ i = out false true := by
    have h := ok i _ (single he (row m i) x)
    have z : answer ((row m i).erase x) x = false := by simp [answer]
    rw [z] at h
    cases t : answer ((row m i).erase x) (next false) <;> rw [t] at h <;> tauto
  exact (by decide : ∀ a b : Model, ¬ ∀ i, i = a ∨ i = b) _ _ all

theorem readable {m e : ℕ} (hm : 2 ≤ m) :
    (∃ f : Finset ℕ → Model, ∀ i r, stretch e (row m i) r → f r = i) ↔ e < 2*m := by
  constructor
  · rintro ⟨f,h⟩
    by_contra! le
    obtain ⟨r,a,b⟩ := (priceCrossover m hm e).mpr le
    exact (by decide : (1:Model) ≠ 2) ((h 1 r a).symm.trans (h 2 r b))
  exact fun small => ⟨readBack m,fun _ _ h => three hm small h⟩
end Seven
