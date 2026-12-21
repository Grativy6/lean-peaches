import RepeatWord

/- Replace a decision by a list of every still-equivalent answer.
   Count positions reported, not bits needed to serialize the list. -/
namespace Ambiguity
open RingJob Selection Origin Slice Alias Finset

variable {h f m : ℕ} [NeZero h]

def honest (f : ℕ) (send : Word h → Finset (Fin h)) :=
  (∀ w, domain f w → (send w).Nonempty) ∧
  (∀ w, domain f w → ∀ i∈send w, edge w i) ∧
  (∀ w, domain f w → ∀ s, w s=true → ∀ i, i∈send (move w s) ↔ s+i∈send w)

def room (h f m : ℕ) [NeZero h] :=
  ∃ send : Word h → Finset (Fin h), honest f send ∧ ∀ w, domain f w → (send w).card≤m

theorem trustworthy (f : ℕ) : honest f (marks (h:=h)) := by
  refine ⟨fun _ g => exists_best g.1,?_,?_⟩
  · exact fun _ _ _ e => (Selection.member.mp e).1
  intro w _ s _ i
  rw [Selection.member,Selection.member,reroot]

theorem unavoidable {send : Word h → Finset (Fin h)} (g : honest f send)
    {w} (p : domain f w) :
    (sym w).card ≤ (send w).card := by
  obtain ⟨a,l⟩ := g.1 w p
  have u : (sym w).image (· + a) ⊆ send w := by
    apply image_subset_iff.mpr
    intro s e
    apply (g.2.2 w p s (yes p.1 e) a).mp
    rwa [fixes.mp e]
  have v := card_le_card u
  rwa [card_image_of_injective _ (add_left_injective a)] at v

theorem best_possible {send : Word h → Finset (Fin h)} (g : honest f send)
    {w} (p : domain f w) : (marks w).card ≤ (send w).card := by
  rw [multiplicity p.1]
  exact unavoidable g p

theorem tight (l : 0<f) (u : f<h) (m : ℕ) :
    room h f m ↔ Nat.gcd h f ≤ m := by
  constructor
  · rintro ⟨v,p,e⟩
    obtain ⟨w,g,q⟩ := RepeatWord.worst l u
    rw [← q]
    exact (unavoidable p g).trans (e w g)
  intro price
  refine ⟨marks,trustworthy _,?_⟩
  intro w g
  rw [multiplicity g.1]
  have t := bounded w
  rw [g.2] at t
  exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left f (by omega)) t).trans price

theorem at18 : (∀ m, room 18 9 m ↔ 9≤m) ∧
    (∀ m, fits 18 5 m ↔ 15≤m) ∧
    (∀ m, ¬fits 18 9 m) := by
  refine ⟨fun m => ?_,fun m => ?_,fun m => ?_⟩
  · rw [tight (by decide) (by decide)];rfl
  · rw [RepeatWord.formula (by decide) (by decide),and_iff_right (by decide)]
  rw [RepeatWord.formula (by decide) (by decide)]
  exact fun x => (by decide : ¬Nat.Coprime 18 9) x.1

theorem at19 : (∀ m, fits 19 9 m ↔ 17≤m) ∧
    (∀ f, 0<f → f<19 → room 19 f 1) := by
  refine ⟨ShortCode.at_nineteen (by decide) (by decide),?_⟩
  intro f p l
  exact ⟨marks,trustworthy _,fun w g => by
    rw [multiplicity g.1,(free_iff w).mp (obstruction First.reader19 g.1)]⟩

end Ambiguity
