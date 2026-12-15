module
public import CleanPeaches.Translation.Trim
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Every locally irredundant list uses the minimum number of rows.
The unit is one labelled endpoint and paid cost. The claim is about
row count for this representation, with all destinations available. -/
@[expose] public section
namespace CleanPeaches.Continuation

variable {P A : Type*} (d : Travel P) {xs ys : List (Row P A)}

def key (x : Row P A) := (x.stop,x.paid)

private theorem here {x y : Row P A} (k : key x = key y) : charge d x.stop y ≤ x.paid := by
  obtain ⟨a,b⟩ := Prod.mk.inj k
  simp [charge,← a,← b,d.stay]

/-- A round trip which fits the original cost returns to the same key. -/
private theorem loop {x y : Row P A} (sep : ∀ i j, d.step i j = 0 → i = j)
    (first : charge d x.stop y ≤ x.paid) (back : charge d y.stop x ≤ y.paid) :
    key y = key x := by
  unfold charge at *
  exact Prod.ext (sep y.stop x.stop (by omega)) (by omega : y.paid = x.paid)

private theorem realizes (tight : Tight d xs) (forward : Covers d xs ys)
    (back : Covers d ys xs) (sep : ∀ i j, d.step i j = 0 → i = j)
    {x : Row P A} (hx : x ∈ xs) : ∃ y ∈ ys, key y = key x := by
  obtain ⟨e,ne,only⟩ := tight.2 x hx
  obtain ⟨y,hy,le,good⟩ := forward x hx e ne
  obtain ⟨z,hz,lt,use⟩ := back y hy e good
  have eq := only z hz ((reach d lt _).trans le) use
  subst z
  exact ⟨y,hy,loop d sep le lt⟩

/-- With two distinct tight rows at one key, no cheaper row can
participate in their local tests, regardless of its answer. -/
private theorem just_two (tight : Tight d xs) {x z : Row P A}
    (hx : x ∈ xs) (hz : z ∈ xs) (k : key x = key z) (different : x ≠ z) :
    x.label ≠ z.label ∧
    ∀ r ∈ xs, charge d x.stop r ≤ x.paid → r = x ∨ r = z := by
  obtain ⟨e,ne,only⟩ := tight.2 x hx
  have other : some z.label = e :=
    Classical.byContradiction (fun n => different (only z hz (here d k) n).symm)
  obtain ⟨f,nf,only'⟩ := tight.2 z hz
  have this : some x.label = f :=
    Classical.byContradiction (fun n => different (only' x hx (here d k.symm) n))
  refine ⟨fun h => ne ((congrArg some h).trans other),?_⟩
  intro r hr le
  by_cases eq : some r.label = e
  · right
    apply only' r hr ((reach d le z.stop).trans (here d k.symm))
    exact fun h => nf ((other.trans eq.symm).trans h)
  exact Or.inl (only r hr le eq)

private theorem second (tight : Tight d xs) (forward : Covers d xs ys) (back : Covers d ys xs)
    (sep : ∀ i j, d.step i j = 0 → i = j) {x z : Row P A}
    (hx : x ∈ xs) (hz : z ∈ xs) (k : key x = key z) (different : x ≠ z)
    (a : A) : ∃ y ∈ ys, key y = key x ∧ y.label ≠ a := by
  obtain ⟨ne,both⟩ := just_two d tight hx hz k different
  have step : FirstDifferent.has (charge d x.stop) Row.label ys x.paid (some a) := by
    by_cases matchA : x.label = a
    · obtain ⟨y,hy,le,good⟩ := forward z hz (some a) (by simpa [← matchA] using ne.symm)
      exact ⟨y,hy,(reach d le _).trans (here d k),good⟩
    exact forward x hx (some a) (by simpa using matchA)
  obtain ⟨y,hy,le,good⟩ := step
  obtain ⟨r,hr,lt,_⟩ := back y hy none (by simp)
  refine ⟨y,hy,?_,fun eq => good (congrArg some eq)⟩
  rcases both r hr ((reach d lt _).trans le) with he|he
  · subst r
    exact loop d sep le lt
  · subst r
    exact loop d sep le ((reach d (here d k.symm) y.stop).trans lt)

open scoped Classical in
private theorem bucket (tight : Tight d xs) (same : Same d xs ys)
    (sep : ∀ i j, d.step i j = 0 → i = j) (p : P × ℕ) :
    (xs.toFinset.filter (fun x => key x = p)).card ≤
    (ys.toFinset.filter (fun y => key y = p)).card := by
  obtain ⟨forward,back⟩ := (local_iff ..).mp same
  let X := xs.toFinset.filter (fun x => key x = p)
  let Y := ys.toFinset.filter (fun y => key y = p)
  change X.card ≤ Y.card
  by_cases small : X.card ≤ 1
  · by_cases empty : X = ∅
    · simp [empty]
    obtain ⟨x,m⟩ := Finset.ne_empty_iff_nonempty.mp empty
    obtain ⟨hx,kx⟩ := Finset.mem_filter.mp m
    obtain ⟨y,hy,ky⟩ := realizes d tight forward back sep (List.mem_toFinset.mp hx)
    exact small.trans (Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr hy,ky.trans kx⟩⟩)
  obtain ⟨x,hx,z,hz,ne⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
  obtain ⟨mx,kx⟩ := Finset.mem_filter.mp hx
  obtain ⟨mz,kz⟩ := Finset.mem_filter.mp hz
  have ax := List.mem_toFinset.mp mx
  have az := List.mem_toFinset.mp mz
  have k := kx.trans kz.symm
  obtain ⟨_,both⟩ := just_two d tight ax az k ne
  have bound : X ⊆ {x,z} := by
    intro r mr
    obtain ⟨m,kr⟩ := Finset.mem_filter.mp mr
    simpa using both r (List.mem_toFinset.mp m) (here d (kx.trans kr.symm))
  obtain ⟨y,hy,ky⟩ := realizes d tight forward back sep ax
  obtain ⟨w,hw,kw,diff⟩ := second d tight forward back sep ax az k ne y.label
  have big : 1 < Y.card := Finset.one_lt_card.mpr
    ⟨w,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw,kw.trans kx⟩,
     y,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy,ky.trans kx⟩,
     fun eq => diff (congrArg Row.label eq)⟩
  exact (Finset.card_le_card bound).trans (Finset.card_le_two.trans big)

theorem smallest (sep : ∀ i j, d.step i j = 0 → i = j)
    (tight : Tight d xs) (same : Same d xs ys) : xs.length ≤ ys.length := by
  classical
  let keys := xs.toFinset.image key ∪ ys.toFinset.image key
  have left : Set.MapsTo key (xs.toFinset : Set (Row P A)) (keys : Set (P × ℕ)) := by
    intro x m
    change key x ∈ keys
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem key (show x ∈ xs.toFinset from m))
  have right : Set.MapsTo key (ys.toFinset : Set (Row P A)) (keys : Set (P × ℕ)) := by
    intro y m
    change key y ∈ keys
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem key (show y ∈ ys.toFinset from m))
  rw [← List.toFinset_card_of_nodup tight.1]
  apply le_trans _ (List.toFinset_card_le ys)
  rw [Finset.card_eq_sum_card_fiberwise left, Finset.card_eq_sum_card_fiberwise right]
  exact Finset.sum_le_sum fun p _ => bucket d tight same sep p

theorem optimal [DecidableEq A] (sep : ∀ i j, d.step i j = 0 → i = j)
    (same : Same d xs ys) : (trim d xs).length ≤ ys.length := by
  obtain ⟨_,eq,tight⟩ := trimmed d xs
  exact smallest d sep tight (fun z b e => (eq z b e).symm.trans (same z b e))

end CleanPeaches.Continuation
