import TwinColumns
import FixedPrice

namespace Window.PrimeBand
open EarnedShelf.Learning EarnedShelf.Gremlin LastStep

def bookAt (p d a : ℕ) : ℕ → Prop := fun z => Same (p^d) z a
def shelf (p d a : ℕ) := a%p^d

-- The punctuation carries one explicitly supplied low-address distinction.
-- No independent observation is attributed to the spelling.
def gremlin (n : ℕ) :=
  inPages ["gremlin", if n%17=1 then "." else "s"]

theorem gremlin_iff (n : ℕ) : gremlin n=true ↔ n%17=1 := by
  unfold gremlin
  split
  · next e => exact iff_of_true (by decide) e
  · next e => exact iff_of_false (by decide) e

theorem live (p d a : ℕ) : Open (bookAt p d a) :=
  ⟨a,automatic (Nat.ModEq.refl _)⟩

theorem nineteen_settled (d a : ℕ) : Settled (shelf 19 d) (bookAt 19 d a) :=
  ⟨shelf 19 d a,live _ _ _,fun z h => (exact19 d z a).mp h⟩

variable {d x y : ℕ}

theorem different (deep : 0<d) (t : Twin d x y) :
    shelf 17 d x ≠ shelf 17 d y := by
  intro eq
  have r := (show x ≡ y [MOD 17^d] from eq).of_dvd (dvd_pow_self 17 deep.ne')
  exact (by decide : ¬1 ≡ 9 [MOD 17])
    (((at_one t.1).trans r).trans (at_nine t.2.1).symm)

theorem two_books (deep : 0<d) (t : Twin d x y) :
    Two (shelf 17 d) (bookAt 17 d x) := by
  refine ⟨x,y,automatic (Nat.ModEq.refl _),t.2.2.symm,different deep t,?_⟩
  intro z h
  rcases (twin_identity deep t z x).mp h with u|⟨u,_⟩|⟨u,_⟩
  · exact Or.inl u
  · exact Or.inl u
  · exact Or.inr u

theorem first_no_is_last (deep : 0<d) (t : Twin d x y) :
    FirstIsLast (shelf 17 d) (bookAt 17 d x) :=
  (first_is_last_iff (live _ _ _)).mpr (two_books deep t)

theorem bit_exact (deep : 0<d) (t : Twin d x y) (ask : ℕ → Bool) :
    Decides (shelf 17 d) (bookAt 17 d x) ask ↔
      ∀ u v, bookAt 17 d x u → bookAt 17 d x v →
        (ask u=ask v ↔ u ≡ v [MOD 17^d]) :=
  no_spare_bit (two_books deep t) ask

theorem gremlin_enough (deep : 0<d) (u v : ℕ) :
    Same (17^d) u v ∧ gremlin u=gremlin v ↔ u ≡ v [MOD 17^d] := by
  have price := dvd_pow_self 17 deep.ne'
  constructor
  · rintro ⟨h,e⟩
    have a := h.lower price
    apply within checks17.1 (by decide) _ h
    rcases lt_trichotomy (u%17) (v%17) with l|q|l
    · have r := listed (by decide) l a
      rw [checks17.2,List.mem_singleton,Prod.mk.injEq] at r
      have hv := (gremlin_iff v).mp (e.symm.trans ((gremlin_iff u).mpr r.1))
      omega
    · exact q
    · have r := listed (by decide) l a.symm
      rw [checks17.2,List.mem_singleton,Prod.mk.injEq] at r
      have hu := (gremlin_iff u).mp (e.trans ((gremlin_iff v).mpr r.1))
      omega
  · intro eq
    have e : u%17=v%17 := eq.of_dvd price
    exact ⟨automatic eq,by unfold gremlin;rw [e]⟩

theorem every_depth (deep : 0<d) :
    ∃ x y, bookAt 17 d x y ∧ shelf 17 d x≠shelf 17 d y ∧
      FirstIsLast (shelf 17 d) (bookAt 17 d x) ∧
      Decides (shelf 17 d) (bookAt 17 d x) gremlin ∧
      ¬Decides (shelf 17 d) (bookAt 17 d x) (fun _ => false) := by
  obtain ⟨a,_,b,_,t⟩ := one_twin deep
  refine ⟨a,b,t.2.2.symm,different deep t,first_no_is_last deep t,?_,?_⟩
  · apply (decides_iff _).mpr
    intro u v l r eq
    exact (gremlin_enough deep u v).mp
      ⟨Same.join l (Same.symm r),eq⟩
  · intro flat
    exact (two_books deep t).start
      ((flat false ⟨a,automatic (Nat.ModEq.refl _),rfl⟩).imp
        (fun _ h => ⟨live _ _ _,fun z k => h.2 z ⟨k,rfl⟩⟩))

end Window.PrimeBand
