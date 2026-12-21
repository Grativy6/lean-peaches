import OneEdge.Valence

/-! The tip edge is invisible to vertex 0. In core A this holds for every
length, in core B the first path vertex must be different from the fork. -/
namespace OneEdge.Cut.Tail
open SimpleGraph Finset
open scoped Classical
variable {k : ℕ} (s b : Bool)

theorem touches (x : C) :
    (∃ v, (net k s b).Adj (c x) v ∧ (net k s b).degree v = 2) ↔
    (∃ y ∈ core s x, valence s y = 2) ∨ (x = 4 ∧ 0 < k) := by
  constructor
  · rintro ⟨y|i|u,e,d⟩
    · exact Or.inl ⟨y,e,by rw [← coreDegree (k := k) s b]; exact d⟩
    · change x = 4 ∧ i.val = 0 at e
      change (net k s b).degree (p i) = 2 at d
      rw [pathDegree] at d
      exact .inr ⟨e.1,by split at d <;> omega⟩
    · exact False.elim e
  · rintro (⟨y,xy,dy⟩ | ⟨eq,lt⟩)
    · exact ⟨c y,xy,(coreDegree s b y).trans dy⟩
    · exact ⟨p 0,⟨eq,rfl⟩,by rw [pathDegree]; simp [lt.ne]⟩

def target (s : Bool) : C := if s then 4 else 3

theorem hit (ok : s = true → 0 < k) : Pass (world k s b) (c 0) 2 := by
  have calcHit (x : C) :
      (x ∈ core s 0 ∧ ((∃ y ∈ core s x, valence s y = 2) ∨ (x = 4 ∧ 0 < k))) ↔
        x = target s := by
    cases s
    · have ne : x ∈ core false 0 → x ≠ 4 :=
        (show ∀ v, v ∈ core false 0 → v ≠ 4 by decide) x
      have aux : ∀ v, (v ∈ core false 0 ∧ (∃ y ∈ core false v, valence false y = 2)) ↔
          v = target false := by decide
      rw [← aux]
      grind only
    · rw [and_iff_left (ok rfl)]
      exact (show ∀ v, (v ∈ core true 0 ∧ ((∃ y ∈ core true v, valence true y = 2) ∨ v = 4)) ↔
          v = target true by decide) x
  refine ⟨c (target s),?_,?_⟩
  · have h := (calcHit (target s)).mpr rfl
    exact ⟨h.1,(touches (k := k) s b _).mpr h.2⟩
  · rintro (x|i|u) ⟨e,q⟩
    · exact congrArg c ((calcHit x).mp ⟨e,(touches s b _).mp q⟩)
    · exact False.elim ((by decide : (0 : C) ≠ 4) e.1)
    · exact False.elim e

theorem shared (k : ℕ) : Same (world k s true) (world k s false) (c 0) := by
  constructor
  · intro v
    exact (depth s true 0 v).trans (depth s false 0 v).symm
  · intro v near w
    change (net k s true).dist (c 0) v ≤ 2 at near
    rw [depth] at near
    rcases v with x|i|u
    · rcases w with y|j|z <;> exact Iff.rfl
    · rcases w with y|j|z <;> exact Iff.rfl
    · have pos : 0 < cd s 0 4 := by cases s <;> decide
      simp only [level] at near
      omega

theorem switch (ok : s = true → 0 < k) :
    Clash (world k s false) (world k s true) :=
  (clash_of (shared s k) (hit s true ok) (leafless s k) (leafy s k)).symm

/-- A degree-two path vertex cannot witness a conflict. An open fork sees
a leaf. A closed fork has two qualifying neighbors. -/
theorem core_witness {q : World (W k)} (e : Clash (world k s b) q) :
    ∃ x : C, Same (world k s b) q (c x) := by
  obtain ⟨v,same,yes,deg,near⟩ := witness e
  change (net k s b).degree v = 3 at deg
  rcases v with x|i|u
  · exact ⟨x,same⟩
  · rw [pathDegree] at deg
    have last : i.val = k := by split at deg <;> omega
    cases b
    · have n := near (t true) (by
        rw [dist_eq_one_iff_adj.mpr (show (world k s false).val.Adj (p i) (t true) from last)]
        decide)
      change 2 ≤ (net k s false).degree (t true) at n
      rw [tipDegree] at n
      contradiction
    · obtain ⟨w,_,unique⟩ := yes
      have h (u : Bool) : t (k := k) u = w :=
        unique (t u) ⟨last,t (!u),⟨rfl,by cases u <;> decide⟩,
          by change (net k s true).degree (t (!u)) = 2; rw [tipDegree]; rfl⟩
      have := (h false).trans (h true).symm
      simp [t] at this
  · rw [tipDegree] at deg
    split at deg <;> omega

end OneEdge.Cut.Tail
