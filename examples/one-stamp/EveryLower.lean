import ClosingTime

namespace ClosingTime

/-! ## A price for hiding all short counts at every survivor book

Each book admits two one-sale extensions with different marks. They may
use the same new ID in different positions, so they need not fit in a
common original. Comparing them with a third, fresh extension gives a
pair that does fit. Stacking these diamonds forces three new marks for
each two levels, then two more above the last level.
-/

variable {T : Type} {d m : Nat} {mark : Book → T}

/-- Restore just one of the missing sales in a strict sublist. -/
private theorem restore_one {z y : Book} (sub : z.Sublist y) (lt : z.length < y.length) :
    ∃ x : Book, z.Sublist x ∧ x.Sublist y ∧ x.length = z.length + 1 := by
  induction sub with
  | slnil => exact (Nat.lt_irrefl _ lt).elim
  | @cons z y a sub _ =>
    exact ⟨a :: z, (List.Sublist.refl z).cons a, sub.cons₂ a, rfl⟩
  | @cons₂ z y a _ ih =>
    simp only [List.length_cons] at lt
    obtain ⟨x, hx, hy, len⟩ := ih (by omega)
    exact ⟨a :: x, hx.cons₂ a, hy.cons₂ a, by simp [len]⟩

private def ExtendsOne (z x : Book) : Prop :=
  x.Nodup ∧ z.Sublist x ∧ x.length = z.length + 1

/-- At a common reading for losses one and two, restore one sale of the
two-sale witness. The restored book must have a different mark. -/
private theorem split_extensions (two : 2 ≤ d) (ok : Detects d mark)
    {z : Book} (many : AllShortCounts d mark z) :
    ∃ a b, ExtendsOne z a ∧ ExtendsOne z b ∧ mark a ≠ mark b := by
  obtain ⟨_, witnesses⟩ := many
  obtain ⟨a, ha, la, ea⟩ := witnesses 1 (by omega) (by omega)
  obtain ⟨y, hy, ly, ey⟩ := witnesses 2 (by omega) two
  unfold lost at la ly
  obtain ⟨b, sub, mid, lb⟩ := restore_one hy.2.1 (by omega)
  refine ⟨a, b, ⟨ha.1, ha.2.1, by omega⟩, ⟨mid.nodup hy.1, sub, lb⟩, ?_⟩
  rw [ea, ← ey]
  exact detects_iff.mp ok y b ⟨hy.1, mid, by omega⟩
    (fun e => by rw [e] at ly; omega)

/-- Use a fresh leading sale to make a diamond, even if the two initial
extensions insert the very same ID in conflicting positions. -/
private theorem split_diamond (two : 2 ≤ d) (ok : Detects d mark)
    {z : Book} (many : AllShortCounts d mark z) :
    ∃ a b u, ExtendsOne z a ∧ ExtendsOne z b ∧ mark a ≠ mark b ∧
      ExtendsOne a u ∧ ExtendsOne b u := by
  obtain ⟨x, y, hx, hy, diff⟩ := split_extensions two ok many
  let i := (x ++ y).max?.getD 0 + 1
  have fresh : i ∉ x ++ y := by
    intro h
    have := List.le_max?_getD_of_mem (k := 0) h
    unfold i at this
    omega
  obtain ⟨a, ha, fa, ne⟩ : ∃ a, ExtendsOne z a ∧ i ∉ a ∧ mark a ≠ mark (i :: z) := by
    by_cases h : mark x = mark (i :: z)
    · exact ⟨y, hy, fun e => fresh (List.mem_append.mpr (.inr e)),
        fun e => diff (h.trans e.symm)⟩
    · exact ⟨x, hx, fun e => fresh (List.mem_append.mpr (.inl e)), h⟩
  obtain ⟨na, sub, la⟩ := ha
  have nu := List.nodup_cons.mpr ⟨fa, na⟩
  have mid := sub.cons₂ i
  exact ⟨a, i :: z, i :: a, ⟨na, sub, la⟩,
    ⟨mid.nodup nu, (List.Sublist.refl z).cons _, rfl⟩, ne,
    ⟨nu, (List.Sublist.refl a).cons _, rfl⟩, ⟨nu, mid, by simp [la]⟩⟩

/-- Each listed mark occurs on a sublist within the top n levels of z. -/
private def Near (mark : Book → T) (z : Book) (n : Nat) (marks : List T) : Prop :=
  ∀ v ∈ marks, ∃ w : Book, w.Sublist z ∧ z.length < w.length + n ∧ mark w = v

private theorem fresh_above (ok : Detects d mark)
    {n : Nat} {marks : List T} {z x : Book} (near : Near mark z n marks)
    (nx : x.Nodup) (sub : z.Sublist x) (lt : z.length < x.length)
    (gap : x.length + n ≤ z.length + d + 1) : mark x ∉ marks := by
  intro mem
  obtain ⟨w, wz, size, e⟩ := near _ mem
  have le := wz.length_le
  exact detects_iff.mp ok x w ⟨nx, wz.trans sub, by omega⟩
    (fun eq => by rw [eq] at lt; omega) e.symm

/-- Each diamond adds two levels and three distinct marks. -/
private theorem diamond_levels (two : 2 ≤ d) (ok : Detects d mark)
    (all : ∀ z : Book, z.Nodup → AllShortCounts d mark z) (n : Nat) (bd : n ≤ d) :
    ∃ (z : Book) (marks : List T), z.Nodup ∧ marks.Nodup ∧
      marks.length = n + n / 2 ∧ Near mark z n marks := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact ⟨[], [], .nil, .nil, rfl, fun _ h => (List.not_mem_nil h).elim⟩
    | 1 =>
      refine ⟨[], [mark []], .nil, by simp, rfl, ?_⟩
      intro v hv
      exact ⟨[], .refl _, by simp, (List.mem_singleton.mp hv).symm⟩
    | k + 2 =>
      obtain ⟨z, vs, nz, nd, len, near⟩ := ih k (by omega) (by omega)
      obtain ⟨a, b, u, ⟨na, za, la⟩, ⟨nb, zb, lb⟩, diff, ⟨nu, au, lu⟩, _, bu, _⟩ :=
        split_diamond two ok (all z nz)
      have zu := za.trans au
      have fa := fresh_above ok near na za (by omega) (by omega)
      have fb := fresh_above ok near nb zb (by omega) (by omega)
      have fu := fresh_above ok near nu zu (by omega) (by omega)
      have ua := detects_iff.mp ok u a ⟨nu, au, by omega⟩
        (fun e => by rw [e] at lu; omega)
      have ub := detects_iff.mp ok u b ⟨nu, bu, by omega⟩
        (fun e => by rw [e] at lu; omega)
      refine ⟨u, mark u :: mark a :: mark b :: vs, nu, ?_, ?_, ?_⟩
      · simp [ua, ub, diff, fa, fb, fu, nd]
      · simp only [List.length_cons]
        omega
      · intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | rfl | rfl | mem
        · exact ⟨u, .refl _, by omega, rfl⟩
        · exact ⟨a, au, by omega, rfl⟩
        · exact ⟨b, bu, by omega, rfl⟩
        · obtain ⟨w, wz, size, e⟩ := near v mem
          exact ⟨w, wz.trans zu, by omega, e⟩

/-- Reuse the detector minimum as a finite pigeonhole principle by
relabelling a dial with the distinct entries of the list. -/
private theorem distinct_bound {vs : List (Fin m)} (nd : vs.Nodup) :
    vs.length ≤ m := by
  by_cases empty : vs.length = 0
  · omega
  have inj : Function.Injective vs.get := by
    have sep := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp nd)
    intro i j eq
    simp only [List.get_eq_getElem] at eq
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt | e | gt
    · exact (sep i.val j.val i.isLt j.isLt lt eq).elim
    · exact e
    · exact (sep j.val i.val j.isLt i.isLt gt eq.symm).elim
  have ok := (dial_iff (m := vs.length) (by omega)).mpr
    (by omega : vs.length - 1 < vs.length)
  have relabel : Detects (vs.length - 1) (fun x => vs.get (dial vs.length (by omega) x)) :=
    detects_iff.mpr fun x y h ne e => detects_iff.mp ok x y h ne (inj e)
  have := (minimum (vs.length - 1) m).mp ⟨_, relabel⟩
  omega

/-- With ambiguity required at every survivor book, even the two losses
one and two force two new marks above the d levels of stacked diamonds. -/
theorem universal_diamond_lower {mark : Book → Fin m} (two : 2 ≤ d) (ok : Detects d mark)
    (all : ∀ z : Book, z.Nodup → AllShortCounts d mark z) : d + d / 2 + 2 ≤ m := by
  obtain ⟨z, vs, nz, nd, len, near⟩ := diamond_levels two ok all d (Nat.le_refl d)
  obtain ⟨a, b, ⟨na, za, la⟩, ⟨nb, zb, lb⟩, diff⟩ := split_extensions two ok (all z nz)
  have fa := fresh_above ok near na za (by omega) (by omega)
  have fb := fresh_above ok near nb zb (by omega) (by omega)
  have many : (mark a :: mark b :: vs).Nodup := by simp [diff, fa, fb, nd]
  simpa only [List.length_cons, len] using distinct_bound many

/-- One spare mark above the detector minimum never suffices uniformly.
For budget two this rules out four marks. -/
theorem universal_lower {mark : Book → Fin m} (two : 2 ≤ d) (ok : Detects d mark)
    (all : ∀ z : Book, z.Nodup → AllShortCounts d mark z) : d + 3 ≤ m := by
  have := universal_diamond_lower two ok all
  omega

end ClosingTime
