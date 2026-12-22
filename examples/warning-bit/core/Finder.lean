import Warnings

/- Invert the legal count. For each positive promised width b, a finite
   search suffices for *all* positive n and k, with no horizon on n. -/
namespace Window.Finder
open Window.K Window.Warning

def target (n k b : Nat) : Prop := k < n ∧ ways n k = 2^b

theorem hit_iff (n k b : Nat) :
    target n k b ↔ Extra n k ∧ width (ways n k) = b := by
  constructor
  · rintro ⟨lt,eq⟩
    have f := no_violation_possible b b (Nat.le_refl _)
    rw [f.1] at f
    exact ⟨(power_iff n k).mpr ⟨lt,b,eq⟩,by rw [eq]; exact f.2⟩
  · rintro ⟨h,eb⟩
    obtain ⟨lt,c,hc⟩ := (power_iff n k).mp h
    have f := no_violation_possible c c (Nat.le_refl _)
    rw [f.1] at f
    exact ⟨lt,by rw [← eb,hc,f.2]⟩

private theorem rising (a b k : Nat) (h : 0 < k) (lt : a < b) :
    ways a k < ways b k := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step := grows b k h
    by_cases eq : a = b
    · rwa [eq]
    · exact Nat.lt_trans (ih (by omega)) step

private theorem min_choices (n k : Nat) (h : 0 < k) : n+1 ≤ ways n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 0
    · subst k; exact Nat.le_of_eq (one_count n).symm
    · have := ih (by omega)
      rw [increment]; omega

theorem bounds (n k b : Nat) (positiveK : 0 < k) (h : target n k b) :
    2*k+1 ≤ n ∧ 2*k ≤ b ∧ n < 2^b := by
  have lo := lower_half n k ((hit_iff _ _ _).mp h).1
  have half : ways (2*k+1) k = 2^(2*k) := (odd_half k).1
  have le : ways (2*k+1) k ≤ ways n k := by
    by_cases eq : 2*k+1=n
    · rw [eq]; exact Nat.le_refl _
    · exact Nat.le_of_lt (rising _ _ _ positiveK (by omega))
  rw [half,h.2] at le
  have mn := min_choices n k positiveK
  rw [h.2] at mn
  exact ⟨lo,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le,mn⟩

-- Each round halves the remaining interval. Rounding down can only
-- propose a candidate. A final exact comparison rules out near misses.
def floorSearch (k goal : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | r+1, lo =>
    let test := lo+2^r
    if ways test k ≤ goal then floorSearch k goal r test
    else floorSearch k goal r lo

theorem search_complete (k goal r lo n : Nat)
    (pos : 0 < k) (eq : ways n k = goal)
    (low : lo ≤ n) (high : n < lo + 2^r) :
    floorSearch k goal r lo = n := by
  induction r generalizing lo with
  | zero => rw [floorSearch]; simp only [Nat.pow_zero] at high; omega
  | succ r ih =>
    rw [Nat.pow_succ] at high
    simp only [floorSearch]
    split
    · rename_i le
      apply ih _ _ (by omega)
      by_cases ok : lo+2^r ≤ n
      · exact ok
      · have := rising n (lo+2^r) k pos (by omega)
        omega
    · rename_i large
      apply ih _ low
      by_cases lt : n < lo+2^r
      · exact lt
      · by_cases same : n = lo+2^r
        · subst n; omega
        · have := rising (lo+2^r) n k pos (by omega)
          omega

def locate (b k : Nat) : Option Nat :=
  let n := floorSearch k (2^b) b 0
  if 0 < k ∧ 2*k ≤ b ∧ k < n ∧ ways n k = 2^b then some n else none

theorem locate_iff (b k n : Nat) :
    locate b k = some n ↔ 0 < k ∧ target n k b := by
  constructor
  · simp only [locate]
    split
    · rename_i h
      intro eq
      rw [← Option.some.inj eq]
      exact ⟨h.1,h.2.2⟩
    · simp
  · rintro ⟨pos,hit⟩
    have range := bounds n k b pos hit
    have eq := search_complete k (2^b) b 0 n pos hit.2 (Nat.zero_le _) (by simpa using range.2.2)
    simp only [locate,eq,ite_eq_left (show 0<k ∧ 2*k≤b ∧ k<n ∧ ways n k=2^b from
      ⟨pos,range.2.1,hit⟩)]

def allAt (b : Nat) : List (Nat × Nat) :=
  (List.range (b/2+1)).filterMap fun k => (locate b k).map fun n => (n,k)

theorem complete_width (b n k : Nat) (pos : 0 < b) :
    (n,k) ∈ allAt b ↔ target n k b := by
  rw [allAt, List.mem_filterMap]
  constructor
  · rintro ⟨j,_,eq⟩
    cases h : locate b j with
    | none => simp [h] at eq
    | some v =>
      simp [h] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ((locate_iff _ _ _).mp h).2
  · intro hit
    have pk : 0 < k := by
      by_cases e : k=0
      · subst k
        have large := Nat.one_lt_pow (n:=b) (a:=2) (by omega) (by decide)
        have := hit.2
        rw [zero_limit] at this
        omega
      · omega
    have lim := (bounds _ _ _ pk hit).2.1
    exact ⟨k,List.mem_range.mpr (by omega),by rw [(locate_iff b k n).mpr ⟨pk,hit⟩];rfl⟩

-- Classification at arbitrary arguments as an effective test. For
-- positive width it enumerates by exponent, including all off-center cases.
theorem universal (n k : Nat) :
    Extra n k ↔ (k=0 ∧ 0<n) ∨ ∃ b, 0 < b ∧ (n,k) ∈ allAt b := by
  constructor
  · intro h
    obtain ⟨lt,b,eq⟩ := (power_iff n k).mp h
    by_cases z : k=0
    · left; omega
    · have hit : target n k b := ⟨lt,eq⟩
      have le := (bounds _ _ _ (by omega : 0 < k) hit).2.1
      exact Or.inr ⟨b,by omega,(complete_width b n k (by omega)).mpr hit⟩
  · rintro (⟨rfl,h⟩|⟨b,p,m⟩)
    · exact (zero_iff _).mpr h
    · exact ((hit_iff _ _ _).mp ((complete_width _ _ _ p).mp m)).1

-- A simple certificate for any proposed floor. Two adjacent counts
-- suffice even if the floor came from a different implementation.
theorem bracket (k b q : Nat) (pk : 0 < k)
    (left : ways q k ≤ 2^b) (right : 2^b < ways (q+1) k) (n : Nat) :
    target n k b ↔ n=q ∧ target q k b := by
  constructor
  · intro h
    have eq := h.2
    have same : n=q := by
      by_cases lt : n<q
      · have := rising n q k pk lt
        omega
      by_cases hi : q+1<n
      · have := rising (q+1) n k pk hi
        omega
      by_cases edge : q+1=n
      · rw [edge] at right; omega
      · omega
    exact ⟨same, same ▸ h⟩
  · rintro ⟨rfl,h⟩
    exact h

-- Keep the remaining search region explicit. This does not assume that
-- the search will be empty at every higher width.
theorem other_iff (n k : Nat) (off : n ≠ 2*k+1) :
    Extra n k ↔ (k=0 ∧ 0<n) ∨ (k=1 ∧ ∃ b, 2 ≤ b ∧ n+1=2^b) ∨
      (k=2 ∧ n=90) ∨ (k=3 ∧ n=23) ∨
      (4 ≤ k ∧ 2*k+1<n ∧ ∃ b, 2*k < b ∧ (n,k) ∈ allAt b) := by
  constructor
  · intro h
    by_cases z : k=0
    · subst k; exact Or.inl ⟨rfl,(zero_iff n).mp h⟩
    right
    by_cases o : k=1
    · subst k; exact Or.inl ⟨rfl,(one_iff n).mp h⟩
    right
    by_cases t : k=2
    · subst k; exact Or.inl ⟨rfl,((two_iff n).mp h).resolve_left (by omega)⟩
    right
    by_cases th : k=3
    · subst k; exact Or.inl ⟨rfl,((three_iff n).mp h).resolve_left (by omega)⟩
    right
    obtain ⟨lt,b,eq⟩ := (power_iff n k).mp h
    have le := lower_half n k h
    have strict := rising (2*k+1) n k (by omega) (by omega)
    rw [(odd_half k).1,eq] at strict
    have hb := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp strict
    exact ⟨by omega,by omega,b,hb,(complete_width _ _ _ (by omega)).mpr ⟨lt,eq⟩⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,b,h,mem⟩)
    · exact (zero_iff n).mpr h
    · exact (one_iff n).mpr h
    · exact (two_iff _).mpr (Or.inr rfl)
    · exact (three_iff _).mpr (Or.inr rfl)
    · exact (universal n k).mpr (Or.inr ⟨b,by omega,mem⟩)

end Window.Finder

#print axioms Window.Finder.hit_iff
#print axioms Window.Finder.bounds
#print axioms Window.Finder.search_complete
#print axioms Window.Finder.locate_iff
#print axioms Window.Finder.complete_width
#print axioms Window.Finder.universal
#print axioms Window.Finder.bracket
#print axioms Window.Finder.other_iff
