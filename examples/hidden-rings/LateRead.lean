import Camera

/- For an observer starting later, sum over all intervening flags.
   Decisions depend on the *display* only through a finite partition.
   If each charged block agrees, any coarser recording agrees. -/
noncomputable section
namespace LateRead
open Camera GapWord Masks Hidden Pattern Calendar Finset
variable {n k m b : ℕ} {μ : Tree} {w : Rates}

/-- Combining reports with the same deterministic output cannot
    reveal different masses if the original reports agreed. -/
theorem post {T : Type} [DecidableEq T] (A : Finset Word) (key : Word → T)
    (f g : Tree) (same : ∀ j, (∑ x ∈ A with key x=j, f x)=∑ x ∈ A with key x=j, g x)
    (test : Word → Prop) [DecidablePred test]
    (coarse : ∀ p ∈ A, ∀ q ∈ A, key p=key q → (test p ↔ test q)) :
    (∑ p ∈ A, if test p then f p else 0)=∑ p ∈ A, if test p then g p else 0 := by
  have into : ∀ p ∈ A, key p∈A.image key := fun _ z => mem_image_of_mem _ z
  rw [← sum_fiberwise_of_maps_to into,← sum_fiberwise_of_maps_to into (fun p =>
    if test p then g p else 0)]
  apply sum_congr rfl
  intro j l
  obtain ⟨x,h,rfl⟩ := mem_image.mp l
  have eq (p) (a : p∈A.filter (fun p => key p=key x)) :
      (test p ↔ test x) := coarse p (mem_filter.mp a).1 x h (mem_filter.mp a).2
  by_cases hx : test x
  · refine (sum_congr rfl fun p t => ite_eq_left ((eq p t).mpr hx)).trans ?_
    exact (same _).trans (sum_congr rfl fun p t => (ite_eq_left ((eq p t).mpr hx)).symm)
  exact sum_congr rfl fun p t => by simp [eq p t,hx]

def identical (u : Word) (n : ℕ) (μ : Tree) (w : Rates) :=
  ∀ (t p : Word), p.length=n → μ (t++(u++p))=weight w (t++(u++p))

/-- The one-date cost at n may be reduced by each change visible
    in the intervening flags. Exempt an entirely unmodified branch. -/
theorem project (le : n≤k) (seen : agreesAfter n b μ w)
    (safe : ∀ u : Word, u.length+n=k → m≤b+changes u ∨ identical u n μ w) :
    agreesAfter k m μ w := by
  intro t d
  rw [Camera.cell,sum_filter,sum_filter,← Nat.add_sub_of_le le,
    split_sum n (k-n),split_sum n (k-n)]
  apply sum_congr rfl
  intro u l
  have r : u.length+n=k := by rw [(membership _ _).mp l];omega
  rcases safe u r with full|id
  · apply post (words n) (display b) (fun p => μ (t++(u++p)))
      (fun p => weight w (t++(u++p)))
    · intro j
      simpa only [Camera.cell,List.append_assoc] using seen (t++u) j
    intro p a q e x
    have sz := ((membership _ _).mp a).trans ((membership _ _).mp e).symm
    rw [display,display,Prod.mk.injEq] at x
    have v := more sz (b:=m) (a:=b) x u full
    have same : display m (u++p)=display m (u++q) := Prod.ext v.1 v.2
    rw [same]
  apply sum_congr rfl
  intro p h
  rw [id t p ((membership _ _).mp h)]

theorem forward (le : n≤k) (seen : agreesAfter n b μ w) : agreesAfter k b μ w :=
  project le seen (fun _ _ => .inl (by omega))

end LateRead
