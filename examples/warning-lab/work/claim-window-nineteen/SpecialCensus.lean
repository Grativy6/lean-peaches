import SquareCount

namespace Window.Nineteen
open Window.Fold Finset

def line (d : ℕ) (x : ℤ) := curve.base d+13*x
def label (d j : ℕ) : ℤ := solve 3 (line d) (view (phase j)) d
def addr (d j : ℕ) := (label d j%(19:ℤ)^d).toNat

theorem line_ok (d : ℕ) : Near 19 13 3 (line d) :=
  ⟨by decide,curve.base d,fun _ => 0,fun _ => Int.ModEq.refl _,by intro x;simp [line]⟩

theorem as_square (d : ℕ) (w : ℤ) :
    reaches d w ↔ square d (solve 3 (line d) w d) := by
  have h := (line_ok d).solves w d
  constructor
  · rintro ⟨x,e⟩
    exact ⟨x,((line_ok d).exact d).mp (Int.ModEq.trans e h.symm)⟩
  · rintro ⟨x,e⟩
    exact ⟨x,(((line_ok d).exact d).mpr e).trans h⟩

theorem label_pos (d j : ℕ) :
    0≤label d j%(19:ℤ)^d := Int.emod_nonneg _ (by positivity)

theorem address_cast (d j : ℕ) :
    (addr d j:ℤ)=label d j%(19:ℤ)^d :=
  Int.toNat_of_nonneg (label_pos _ _)

theorem small_address (d j : ℕ) : addr d j<19^d := by
  have e : (addr d j:ℤ)<(19:ℤ)^d := by
    rw [address_cast]
    exact Int.emod_lt_of_pos _ (by positivity)
  exact_mod_cast e

theorem address_rule (d j : ℕ) :
    line d (addr d j) ≡ view (phase j) [ZMOD (19:ℤ)^d] := by
  have e : (addr d j:ℤ) ≡ label d j [ZMOD (19:ℤ)^d] := by
    rw [address_cast];exact Int.emod_emod _ _
  exact (((line_ok d).exact d).mpr e).trans ((line_ok d).solves _ _)

theorem square_at (d j : ℕ) : reaches d (view (phase j)) ↔ square d (addr d j) := by
  have h := address_rule d j
  constructor
  · rintro ⟨x,e⟩
    exact ⟨x,((line_ok d).exact d).mp (Int.ModEq.trans e h.symm)⟩
  · rintro ⟨x,e⟩
    exact ⟨x,(((line_ok d).exact d).mpr e).trans h⟩

theorem no_repeats {d x y : ℕ} (a : x<19^d) (b : y<19^d)
    (e : addr d x=addr d y) : x=y := by
  have u := address_rule d x
  rw [e] at u
  exact ((view_exact d x y).mp (u.symm.trans (address_rule d y))).eq_of_lt_of_lt a b

theorem all_addresses {d i : ℕ} (hi : i<19^d) : ∃ j<19^d, addr d j=i := by
  let f : Fin (19^d) → Fin (19^d) := fun j => ⟨addr d j.val,small_address _ _⟩
  have inj : Function.Injective f := by
    intro x y e
    exact Fin.ext (no_repeats x.isLt y.isLt (congrArg Fin.val e))
  obtain ⟨j,h⟩ := Finite.surjective_of_injective inj ⟨i,hi⟩
  exact ⟨j.val,j.isLt,congrArg Fin.val h⟩

theorem phase_count (d : ℕ) :
    tally (19^d) (fun j => reaches d (view (phase j)))=sqCount d := by
  unfold sqCount tally
  apply card_bij (fun j _ => addr d j)
  · intro i e
    exact item.mpr ⟨small_address _ _,(square_at d i).mp (item.mp e).2⟩
  · intro i a j b eq
    exact no_repeats (item.mp a).1 (item.mp b).1 eq
  · intro i m
    obtain ⟨s,r⟩ := item.mp m
    obtain ⟨j,l,rfl⟩ := all_addresses s
    exact ⟨j,item.mpr ⟨l,(square_at _ _).mpr r⟩,rfl⟩

end Window.Nineteen
