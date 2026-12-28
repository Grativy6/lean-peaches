import TenBands
import Totals

noncomputable section
namespace ShortRate
open Window.K Window.Warning Window.Witness Window.Slots

/-- c is measured in hundredths. Give the comparison access even to
    the four extra low digits from a matching remainder. -/
def demand (c u : ℕ) := (c*u+99)/100
def uniformRate (c : ℕ) :=
  ∀ u v : ℕ, base ≤ u → demand c u + 4 ≤ v →
    quote u v (demand c u+4) (demand c v)

theorem cost_min {m d H r : ℕ} (ok : method m d H r) : 8*m ≤ d ∧ 1 ≤ r := by
  rcases ok with ⟨rfl,room,_⟩ | ⟨t,_,rfl,rfl,rfl,rfl⟩
  · refine ⟨?_,le_refl _⟩
    by_contra! bad
    have bound := Nat.mul_le_mul_left (H-1) (show d+1 ≤ 8*m by omega)
    have cheap := Nat.mul_le_mul_right (16*m)
      (show H-1 ≤ H-1+13*(d+1)+2 by omega)
    nlinarith only [room,bound,cheap]
  · omega

theorem cheaper {c : ℕ} (hi : c≤989) :
    demand c 1048600+4 ≤ 10370658 ∧
    ¬quote 1048600 10370658 (demand c 1048600+4) (demand c 10370658) := by
  have first : demand c 1048600+4 ≤ 10370658 := by unfold demand;omega
  refine ⟨first,?_⟩
  rintro ⟨m,d,H,r,possible,other,here⟩
  obtain ⟨degree,order⟩ := cost_min possible
  have cap := (Nat.mul_le_mul_right (m-r) first).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left order _))
  have bound := here.trans cap
  unfold Bill at other bound
  unfold demand at other
  omega

theorem sharp (c : ℕ) : uniformRate c ↔ 990 ≤ c := by
  constructor
  · intro rule
    by_contra! low
    exact (cheaper (by omega : c≤989)).2
      (rule _ _ (by decide : base ≤ 1048600) (cheaper (by omega : c≤989)).1)
  · intro high u v large far
    have sub (z : ℕ) : need z ≤ demand c z := by
      have := Nat.mul_le_mul_right z high
      unfold need demand;omega
    obtain ⟨m,d,H,r,ok,other,here⟩ :=
      full_quote (v:=v) large (by have := sub u;unfold need at this;omega)
    exact ⟨m,d,H,r,ok,other.trans (sub v),
      here.trans (Nat.mul_le_mul_right _ (by have := sub u;omega))⟩

theorem other_qualifies {x : ℕ} (hit : Extra x 16) (diff : x ≠ 33) : qualifies x :=
  contains (every_extra hit diff)

theorem closes {x y : ℕ} (stronger : qualifies x) (no : ¬Extra x 16)
    (same : x%16=y%16) : Extra y 16 ↔ y=33 := by
  constructor
  · intro hit
    by_contra diff
    exact no ((unique stronger (other_qualifies hit diff) same).symm ▸ hit)
  · rintro rfl
    exact halfway 16

def rejected (x : ℕ) := qualifies x ∧ ¬Extra x 16

theorem remaining :
    (rowsOf 16).Finite ∧ {x|rejected x}.Finite ∧
      (rowsOf 16).ncard + {x|rejected x}.ncard ≤ 17 := by
  let hits := rowsOf 16
  let no := {x | rejected x}
  let f (x : ℕ) := if x=33 then 16 else x%16
  have mem (x : ℕ) (h : x ∈ hits ∪ no) (ne : x≠33) : qualifies x := by
    rcases h with one|two
    · exact other_qualifies ((paid_warning _ _).mp one) ne
    · exact two.1
  have bound : Set.MapsTo f (hits ∪ no) (Set.Iio 17) := by
    intro x _
    change f x < 17
    unfold f;split <;> omega
  have inj : Set.InjOn f (hits ∪ no) := by
    intro x hx y hy eq
    by_cases nx : x=33
    · by_cases ny : y=33
      · exact nx.trans ny.symm
      · simp [f,nx,ny] at eq;omega
    by_cases ny : y=33
    · simp [f,nx,ny] at eq;omega
    exact unique (mem _ hx nx) (mem _ hy ny) (by simpa [f,nx,ny] using eq)
  have fin := Set.Finite.of_injOn bound inj (Set.finite_Iio _)
  have fh := fin.subset (Set.subset_union_left (s:=hits) (t:=no))
  have fn := fin.subset (Set.subset_union_right (s:=hits) (t:=no))
  have sep : Disjoint hits no :=
    Set.disjoint_left.mpr fun x yes bad => bad.2 ((paid_warning _ _).mp yes)
  have cap := Set.ncard_le_ncard_of_injOn f bound inj (Set.finite_Iio _)
  rw [Set.ncard_union_eq sep fh fn] at cap
  have amount : (Set.Iio (17:ℕ)).ncard=17 := by
    rw [Set.ncard_eq_toFinset_card _ (Set.finite_Iio _)]
    simp
  rw [amount] at cap
  exact ⟨fh,fn,cap⟩

end ShortRate
