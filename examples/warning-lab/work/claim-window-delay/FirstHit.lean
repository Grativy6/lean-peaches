import BranchesByDegree

namespace Window.Delay
open Window.Narrow Window.Warning Finset

theorem winning_change {k n d : ℕ} (hk : 0<k) (win : Extra n k)
    (lo : 2^d≤n) (hi : n<2^(d+1)) :
    delay k d (n%2^d)=1 := by
  have a := Nat.mod_lt n (Nat.two_pow_pos d)
  have e := (two_halves n d hi).resolve_left (by omega)
  rw [immediate,←e]
  exact (strict_depth hk (a.trans_le lo) win).ne'

theorem not_hidden {k n d : ℕ} (hk : 0<k) (win : Extra n k)
    (lo : 2^d≤n) (hi : n<2^(d+1)) : n%2^d ∉ hidden k d := by
  intro a
  exact (immediate _ _ _).mp (winning_change hk win lo hi)
    (beq_iff_eq.mp (List.mem_filter.mp a).2)

theorem allocation {k d : ℕ} (hk : 0<k) (s : Finset ℕ)
    (hits : ∀ n∈s, 2^d≤n ∧ n<2^(d+1) ∧ Extra n k) :
    s.card + 2*(hidden k d).length ≤ available k d := by
  let f := fun n => n % 2^d
  let t := (hidden k d).toFinset
  have rep (n : ℕ) (mem : n∈s) : n=f n+2^d :=
    (two_halves _ _ (hits _ mem).2.1).resolve_left (by
      have := Nat.mod_lt n (Nat.two_pow_pos d)
      have a := (hits _ mem).1
      omega)
  have inj : Set.InjOn f ↑s := by
    intro a ha b hb e
    exact (rep _ ha).trans ((congrArg (·+2^d) e).trans (rep _ hb).symm)
  have dis : Disjoint (s.image f) t := by
    apply disjoint_left.mpr
    intro y mem mt
    obtain ⟨n,h,rfl⟩ := mem_image.mp mem
    obtain ⟨l,u,e⟩ := hits _ h
    exact not_hidden hk e l u (List.mem_toFinset.mp mt)
  have sub : s.image f ∪ t ⊆ (active k d).toFinset := by
    intro x mem
    apply List.mem_toFinset.mpr
    rcases mem_union.mp mem with a|b
    · obtain ⟨n,h,rfl⟩ := mem_image.mp a
      obtain ⟨l,_,e⟩ := hits _ h
      exact (active_iff hk _ _).mpr (hit_mixed hk e l)
    · exact (List.mem_filter.mp (List.mem_toFinset.mp b)).1
  have e := card_le_card sub
  have ht : (hidden k d).Nodup := (distinct hk d).filter _
  rw [card_union_of_disjoint dis,card_image_of_injOn inj,List.toFinset_card_of_nodup (distinct hk d)] at e
  have z : t.card=(hidden k d).length := List.toFinset_card_of_nodup ht
  have := hidden_bound hk d
  have := Window.Delay.price hk d
  omega

end Window.Delay
