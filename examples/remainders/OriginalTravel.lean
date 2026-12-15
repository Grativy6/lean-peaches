import Sources
import CleanPeaches.Translation.Continuation

/-! A finite test for original rows under price, distance and source loss.
Cheaper rows that can reach a cell for its price may be credited in full
when solving that cell. -/
namespace PrimeWorkshop.OriginalTravel
open CleanPeaches.Continuation Loss Sources
variable {ι σ P : Type*} [DecidableEq ι] [DecidableEq σ]
variable (d : Travel P) (r : ι → Row P ℕ)

def available (s : Finset ι) (z : P) (b : ℕ) :=
  s.filter fun i => charge d z (r i) ≤ b

def home (s : Finset ι) (x : ι) :=
  available d r s (r x).stop (r x).paid

def localRows (s t : Finset ι) (x : ι) :=
  (home d r s x).filter fun i => (r i).paid < (r x).paid ∨ i ∈ t

variable (g : ι → σ)

def carries (s t : Finset ι) (k : ℕ) :=
  ∀ z b, protects g (fun i => (r i).label) (available d r s z b) (available d r t z b) k

variable {s t : Finset ι} {k : ℕ}

theorem at_home (sub : t ⊆ s) :
    carries d r g s t k ↔
    ∀ x ∈ s, protects g (fun i => (r i).label) (home d r s x) (localRows d r s t x) k := by
  constructor
  · intro h x _ gone size
    apply (equality ..).mpr
    intro m pos a
    rw [reading,reading]
    constructor
    · intro test
      have go := (equality ..).mp (h (r x).stop (r x).paid gone size) m pos a
      rw [reading,reading] at go
      apply go.mp
      intro i hi
      obtain ⟨mem,alive⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi,afford⟩ := Finset.mem_filter.mp mem
      exact test i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨sub hi,afford⟩,Or.inr hi⟩,alive⟩)
    · intro test i hi
      obtain ⟨mem,alive⟩ := Finset.mem_filter.mp hi
      exact test i (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).1,alive⟩)
  intro h z b gone size
  apply (equality ..).mpr
  intro m pos a
  rw [reading,reading]
  constructor
  · intro test
    by_contra! fails
    obtain ⟨u,mem,ne⟩ := fails
    let bad := (live g (available d r s z b) gone).filter fun i => (r i).label % m ≠ a
    obtain ⟨x,hx,minimal⟩ := Finset.exists_min_image bad (fun i => (r i).paid)
      ⟨u,Finset.mem_filter.mpr ⟨mem,ne⟩⟩
    obtain ⟨survives,wrong⟩ := Finset.mem_filter.mp hx
    obtain ⟨afford,alive⟩ := Finset.mem_filter.mp survives
    obtain ⟨orig,can⟩ := Finset.mem_filter.mp afford
    have go := (equality ..).mp (h x orig gone size) m pos a
    rw [reading,reading] at go
    have localTest : ∀ i ∈ live g (localRows d r s t x) gone, (r i).label % m = a := by
      intro i hi
      obtain ⟨localMem,left⟩ := Finset.mem_filter.mp hi
      obtain ⟨homeMem,usingRow⟩ := Finset.mem_filter.mp localMem
      obtain ⟨src,cost⟩ := Finset.mem_filter.mp homeMem
      have within := (reach d (x:=r x) (y:=r i) cost z).trans can
      rcases usingRow with cheap|kept
      · by_contra badValue
        apply cheap.not_ge
        exact minimal i (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨src,within⟩,left⟩,badValue⟩)
      exact test i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨kept,within⟩,left⟩)
    have self : x ∈ home d r s x :=
      Finset.mem_filter.mpr ⟨orig,by simp [charge,d.stay]⟩
    exact wrong (go.mp localTest x (Finset.mem_filter.mpr ⟨self,alive⟩))
  · intro test i hi
    obtain ⟨mem,alive⟩ := Finset.mem_filter.mp hi
    obtain ⟨orig,can⟩ := Finset.mem_filter.mp mem
    exact test i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨sub orig,can⟩,alive⟩)

omit [DecidableEq σ] in
theorem independent (sep : ∀ p q, d.step p q = 0 → p = q)
    (x : ι) {u : Finset ι}
    (same : ∀ i, (r i).stop = (r x).stop → (r i).paid = (r x).paid → (i ∈ t ↔ i ∈ u)) :
    localRows d r s t x = localRows d r s u x := by
  ext i
  simp only [localRows,home,available,Finset.mem_filter,charge]
  refine and_congr_right fun mem => ?_
  by_cases cheap : (r i).paid < (r x).paid
  · simp [cheap]
  have h := (Finset.mem_filter.mp mem).2
  have samePlace := sep (r i).stop (r x).stop (by omega)
  rw [same i samePlace (by omega)]

variable [DecidableEq P]

def point (i : ι) := ((r i).stop, (r i).paid)
def group (u : Finset ι) (p : P × ℕ) := u.filter fun i => point r i = p

/-- A test at a given stop and price only needs the proposed selection
in that group. Strictly cheaper contributions are accounted for in full. -/
theorem together (sep : ∀ p q, d.step p q = 0 → p = q) (sub : t ⊆ s) :
    carries d r g s t k ↔ ∀ x ∈ s, protects g (fun i => (r i).label)
      (home d r s x) (localRows d r s (group r t (point r x)) x) k := by
  rw [at_home d r g sub]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  have eq : localRows d r s t x = localRows d r s (group r t (point r x)) x := by
    apply independent d r sep x
    intro i hs hp
    simp [group,point,hs,hp]
  rw [eq]

/-- If the choice in each group is cheapest among eligible choices there,
then the total cannot be improved by trading rows between groups. -/
theorem optimal (sep : ∀ p q, d.step p q = 0 → p = q)
    {allowed u : Finset ι} (eligible : allowed ⊆ s) (sub : t ⊆ allowed)
    (least : ∀ x ∈ s, ∀ w ⊆ group r allowed (point r x),
      protects g (fun i => (r i).label) (home d r s x) (localRows d r s w x) k →
      (group r t (point r x)).card ≤ w.card)
    (budget : u ⊆ allowed) (ok : carries d r g s u k) : t.card ≤ u.card := by
  have tall (v : Finset ι) (hv : v ⊆ allowed) :
      v.card = ∑ p ∈ s.image (point r), (group r v p).card := by
    exact Finset.card_eq_sum_card_fiberwise (f:=point r) (s:=v) (t:=s.image (point r))
      (fun _ e => Finset.mem_image_of_mem _ (eligible (hv e)))
  rw [tall t sub,tall u budget]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  exact least x hx _ (Finset.filter_subset_filter _ budget)
    ((together d r g sep (budget.trans eligible)).mp ok x hx)

end PrimeWorkshop.OriginalTravel
