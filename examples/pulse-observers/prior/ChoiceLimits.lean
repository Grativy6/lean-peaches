import Balance

noncomputable section
namespace ChoiceLimits
open Personal Support Ten Gentle Balance Basket Set

def fits (h : ℕ → ℝ) := floorOK h ∧ T h (turn h) ≤ B 3
def edge (h : ℕ → ℝ) (x : ℝ) := zone x ∧ T h x = B 3 ∧ 0 ≤ change h x

variable (h : ℕ → ℝ)

theorem minimum_required {v : ℕ → ℝ} (p : reads v) (q : honors v h) :
    T h (turn h) ≤ B 3 := by
  have k := Compare.support p q (inside_turn h)
  rwa [zero,zero_mul,add_zero] at k

theorem can_run : (∃ v, reads v ∧ honors v h) ↔ fits h := by
  constructor
  · rintro ⟨v,p,q⟩
    exact ⟨floor_needed p q,minimum_required h p q⟩
  · rintro ⟨p,q⟩
    exact ⟨_,funded h (inside_turn h) q,respects h p _⟩

theorem find_edge (ok : fits h) : ∃ x, edge h x := by
  have z := inside_turn h
  have c : ContinuousOn (T h) (Icc Support.tail (turn h)) :=
    (sum_cont h).mono (fun _ hi => ⟨hi.1,hi.2.trans z.2⟩)
  obtain ⟨x,⟨l,r⟩,eq⟩ := intermediate_value_Icc' z.1 c
    (show B 3 ∈ Icc _ _ from ⟨ok.2,(first_expensive h).le⟩)
  have k : zone x := ⟨l,r.trans z.2⟩
  refine ⟨x,k,eq,?_⟩
  rcases r.eq_or_lt with e|lt
  · rw [e,zero]
  linarith only [falls h k z lt,zero h]

theorem determined {x y : ℝ} (fl : floorOK h) (a : edge h x) (b : edge h y) :
    W h x = W h y := by
  have p := Compare.best fl a.1 a.2.1 a.2.2
  have q := Compare.best fl b.1 b.2.1 b.2.2
  exact le_antisymm (p.2 _ q.1) (q.2 _ p.1)

def index (ok : fits h) := Classical.choose (find_edge h ok)
def value (ok : fits h) := W h (index h ok)
def recommendation (ok : fits h) := level h (index h ok)

theorem solves (ok : fits h) : edge h (index h ok) :=
  Classical.choose_spec (find_edge h ok)

theorem receipt (ok : fits h) :
    reads (recommendation h ok) ∧ honors (recommendation h ok) h ∧
    covers (recommendation h ok) (value h ok) ∧ optimal h (value h ok) := by
  obtain ⟨z,pay,k⟩ := solves h ok
  exact ⟨funded h z pay.le,respects h ok.1 _,covers_all (guarded h z),
    Compare.best ok.1 z pay k⟩

/-- A finite vector of individual limits plus one final target. -/
theorem exact_iff (Y : ℝ) :
    possible h Y ↔ ∃ ok : fits h, value h ok ≤ Y := by
  constructor
  · rintro ⟨v,p,l,w⟩
    have ok := (can_run h).mp ⟨v,p,l⟩
    exact ⟨ok,(receipt h ok).2.2.2.2 Y ⟨v,p,l,w⟩⟩
  · rintro ⟨ok,k⟩
    obtain ⟨v,p,e,w⟩ := (receipt h ok).2.2.2.1
    exact ⟨v,p,e,fun f t z a b c d =>
      (w f t z a b c d).trans (mul_le_mul_of_nonneg_left k pp_pos.le)⟩

theorem more_room {g : ℕ → ℝ} (ok : fits h) (le : ∀ i, live i → h i ≤ g i) :
    ∃ yes : fits g, value g yes ≤ value h ok :=
  (exact_iff g _).mp (relaxation (receipt h ok).2.2.2.1 le)

end ChoiceLimits
