import Ask

namespace Window.Live
open Window.Warning Window.Warning.Lift Window.K Finset

-- Here the private bit is available BEFORE the first public probe.
-- It selects one of two complete decision trees.
def Early (d : ℕ) :=
  ∃ save : ℕ → Fin 2, ∃ plan : Fin 2 → Plan d, ∃ read : Fin 2 → List Bool → ℕ → Prop,
    ∀ n≥15, ∀ t, read (save n) (record (k:=14) (plan (save n)) n) t ↔ Extra (n+t) 14

theorem early_iff (d : ℕ) :
    Early d ↔ ∃ save : ℕ → Fin 2, ∃ plan : Fin 2 → Plan d,
      ∀ c x y, 15≤x → 15≤y → save x=c → save y=c →
      record (k:=14) (plan c) x=record (k:=14) (plan c) y → Same 14 x y := by
  constructor
  · rintro ⟨save,plan,read,h⟩
    refine ⟨save,plan,?_⟩
    intro c x y a b e f g t
    rw [←h x a,←h y b,e,f,g]
  · rintro ⟨save,plan,ok⟩
    refine ⟨save,plan,fun c r t =>
      ∃ x≥15, save x=c ∧ record (k:=14) (plan c) x=r ∧ Extra (x+t) 14,?_⟩
    intro n hn t
    exact ⟨fun ⟨x,a,e,g,hit⟩ => (ok _ x n a hn e rfl g t).mp hit,
      fun hit => ⟨n,hn,rfl,rfl,hit⟩⟩

theorem extra_phase {d : ℕ} (plan : Plan d) (S : Finset (Fin 15))
    (cap : d<5) (guarded : ∀ i∈S, ∀ j, observations plan i=observations plan j → i=j) :
    S.card≤7 := by
  have inj : Set.InjOn (observations plan) S := fun i h j _ e => guarded i h j e
  have lo := tree_bound plan S inj
  have missing : ∃ j : Fin 15, j ∉ S := by
    by_contra! full
    rw [show S=univ from eq_univ_of_forall full,card_univ,Fintype.card_fin] at lo
    omega
  obtain ⟨j,out⟩ := missing
  have aug : Set.InjOn (observations plan) (↑(insert j S) : Set (Fin 15)) := by
    intro a ha b hb e
    rcases mem_insert.mp ha with rfl|u
    · rcases mem_insert.mp hb with rfl|v
      · rfl
      · exact (guarded b v _ e.symm).symm
    · exact guarded _ u _ e
  have high := tree_bound plan _ aug
  rw [card_insert_of_notMem out] at high
  omega

theorem early_floor {d : ℕ} (h : Early d) : 5≤d := by
  by_contra! cap
  obtain ⟨save,plan,ok⟩ := (early_iff _).mp h
  have replay (c : Fin 2) (i : Fin 15) :
      record (k:=14) (plan c) (row i+16) = observations (plan c) i :=
    record_parity _ _ _ _ ((parity_phase (by decide : 0<14) _ _).mpr (Nat.add_mod_right _ _))
  have select (i : Fin 15) : save (row i) ≠ save (row i+16) := by
    intro e
    exact separate (by decide : 0<14) (by unfold row;omega) (by unfold row;omega) (halfway 14)
      (ok _ (row i) (row i+16) (by unfold row;omega) (by unfold row;omega) e rfl
        (replay _ _).symm)
  have budget (c : Fin 2) (S : Finset (Fin 15)) (hc : ∀ i∈S, save (row i)=c) : S.card≤7 := by
    apply extra_phase (plan c) _ cap
    intro i hi j eq
    have a := hc i hi
    by_cases b : save (row j)=c
    · have e := ok c (row i) (row j) (by unfold row;omega) (by unfold row;omega) a b eq
      rcases lt_trichotomy i j with lt|same|gt
      · exact (separate (by decide : 0<14) (by unfold row;omega) (by unfold row;omega)
          (halfway 14) e).elim
      · exact same
      · have rev : Same 14 (row j) (row i) := fun t => (e t).symm
        exact (separate (by decide : 0<14) (by unfold row;omega) (by unfold row;omega)
          (halfway 14) rev).elim
    have e : save (row j+16)=c := by have := select j;omega
    have f := ok c (row i) (row j+16) (by unfold row;omega) (by unfold row;omega)
      a e (eq.trans (replay _ _).symm)
    exact (separate (by decide : 0<14) (by unfold row;omega) (by unfold row;omega)
      (halfway 14) f).elim
  let zero := fun i => save (row i)=0
  have a := budget 0 (univ.filter zero) (fun _ hi => (mem_filter.mp hi).2)
  have b := budget 1 (univ.filter fun i => ¬zero i) (by
    intro i hi
    have u : save (row i) ≠ 0 := (mem_filter.mp hi).2
    omega)
  have e := card_filter_add_card_filter_not (s:=univ) zero
  rw [card_univ,Fintype.card_fin] at e
  omega

end Window.Live
