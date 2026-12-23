import FirstStable
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s t : Finset ℕ} {F : R[X]} {i j x y b : ℕ}

theorem continue_side (hi : i∈s) (hj : j∈s) (ne : i≠j)
    (p : x≡i [MOD 2^radius s i]) (q : y≡j [MOD 2^radius s j]) :
    x≠y ∧ common x y=common i j := by
  have c := reach (le_refl (radius s i)) (mem_erase.mpr ⟨Ne.symm ne,hj⟩)
  have e := reach (le_refl (radius s j)) (mem_erase.mpr ⟨ne,hi⟩)
  rw [common_symm j i] at e
  have x' := p.of_dvd (Nat.pow_dvd_pow _ c)
  have y' := q.of_dvd (Nat.pow_dvd_pow _ e)
  have no : ¬x≡y [MOD 2^(common i j+1)] := by
    intro same
    exact Nat.not_succ_le_self _ ((pair_iff ne _).mp ((x'.symm.trans same).trans y'))
  have diff : x≠y := fun h => no (h.symm ▸ Nat.ModEq.refl _)
  have less := Nat.pow_dvd_pow 2 (Nat.le_succ (common i j))
  have same := ((x'.of_dvd less).trans ((pair_iff ne _).mpr le_rfl)).trans
    (y'.symm.of_dvd less)
  have a := (pair_iff diff _).mp same
  rw [pair_iff diff] at no
  exact ⟨diff,by omega⟩

/-- A relabeling preserving the number of shared low bits of every pair. -/
structure Same (s t : Finset ℕ) (f : ℕ → ℕ) : Prop where
  maps : Set.MapsTo f s t
  one : Set.InjOn f s
  onto : Set.SurjOn f s t
  bits : ∀ i∈s, ∀ j∈s, i≠j → common (f i) (f j)=common i j

theorem to_other (h : Record F s (radius s)) (g : Record F t (radius t))
    (pos : t.Nonempty) (i : ℕ) (hi : i∈s) :
    ∃ j∈t, ∃ n : ℕ, n≡i [MOD 2^radius s i] ∧ n≡j [MOD 2^radius t j] ∧
       Passes F (threshold s+threshold t) n := by
  let b := threshold s+threshold t
  have a : rent s i+radius s i ≤ b := (to_top hi).trans (Nat.le_add_right _ _)
  obtain ⟨u,v,_⟩ := h.address_ok hi a
  have e (j) (hj : j∈t) : rent t j+radius t j≤b := (to_top hj).trans (Nat.le_add_left _ _)
  obtain ⟨j,hj,f⟩ := (g.complete pos e _).mp v
  exact ⟨j,hj,_,u,g.owns hj (e _ hj) f,v⟩

theorem record_shape (h : Record F s (radius s)) (g : Record F t (radius t))
    (pos : t.Nonempty) : ∃ f, Same s t f := by
  choose! f hf pick left right deep using to_other h g pos
  have m : Set.MapsTo f s t := fun _ l => hf _ l
  have one : Set.InjOn f s := by
    intro i hi j hj eq
    have p := right i hi
    have q := right j hj
    rw [←eq] at q
    let B := threshold s+threshold t
    have l : rent t (f i)+radius t (f i)≤threshold t := to_top (hf _ hi)
    have u : rent t (f i)+radius t (f i)≤B := l.trans (Nat.le_add_left _ _)
    have same := ((g.within (hf _ hi) u p).mp (deep i hi)).trans
      ((g.within (hf _ hi) u q).mp (deep j hj)).symm
    have lt : radius s j≤lengths t B (f i) := by
      have := to_top (show j∈s from hj)
      unfold lengths B;omega
    have r := (same.of_dvd (Nat.pow_dvd_pow _ lt)).trans (left j hj)
    exact no_shared hi hj le_rfl le_rfl (left i hi) r
  have card := g.deg.symm.trans h.deg
  refine ⟨f,m,one,Finset.surjOn_of_injOn_of_card_le f m one card.le,?_⟩
  intro i hi j hj ne
  have v := continue_side hi hj ne (left i hi) (left j hj)
  have a := continue_side (hf i hi) (hf j hj) (fun e => ne (one hi hj e)) (right i hi) (right j hj)
  exact a.2.symm.trans v.2

end Window.Addresses
