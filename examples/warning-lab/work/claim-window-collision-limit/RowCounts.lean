import FixedExponent
import ControlPath

namespace Window.FixedPair
open Window.PrimeBand Window.Address Finset

def options (p b d : ℕ) := (aloud p b d).toFinset
def count (p b d : ℕ) := (options p b d).card

variable {d b n x y p : ℕ}

theorem member (hp : 0<p) :
    n∈options p b d ↔ n < p^d ∧ Seen (p^d) b n := by
  rw [options,List.mem_toFinset,exact_list hp]

theorem positive (hp : 0<p) :
    0<count p b d ↔ ∃ n, Seen (p^d) b n := by
  rw [count,card_pos]
  constructor
  · rintro ⟨z,e⟩
    exact ⟨z,((member hp).mp e).2⟩
  · rintro ⟨z,e⟩
    exact ⟨_,(member hp).mpr ⟨Nat.mod_lt _ (Nat.pow_pos hp),
      same_seen e (Nat.mod_modEq z _)⟩⟩

theorem one_if_agree {x y : ℕ} (a : x∈options 17 b d) (z : y∈options 17 b d)
    (eq : x%17=y%17) : x=y := by
  obtain ⟨p,u⟩ := (member (by decide : 0<17)).mp a
  obtain ⟨q,w⟩ := (member (by decide : 0<17)).mp z
  exact (within checks17.1 (by decide) eq (u.same w)).eq_of_lt_of_lt p q

theorem order_two (deep : 0<d) (a : x∈options 17 b d) (z : y∈options 17 b d)
    (ne : x≠y) :
    (x%17=1 ∧ y%17=9) ∨ (y%17=1 ∧ x%17=9) := by
  obtain ⟨p,u⟩ := (member (by decide : 0<17)).mp a
  obtain ⟨q,w⟩ := (member (by decide : 0<17)).mp z
  exact first_mod_of_same deep (u.same w) (fun e => ne (e.eq_of_lt_of_lt p q))

theorem at_most (deep : 0<d) (b : ℕ) : count 17 b d≤2 := by
  by_cases few : count 17 b d≤1
  · omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (lt_of_not_ge few : 1<(options 17 b d).card)
  have pair := order_two deep hx hy ne
  have sub : options 17 b d⊆{x,y} := by
    intro z hz
    rw [mem_insert,mem_singleton]
    by_cases e : z=x
    · exact .inl e
    · have keys := order_two deep hz hx e
      exact Or.inr (one_if_agree hz hy (by omega))
  exact (card_le_card sub).trans_eq (card_pair ne)

theorem exact_two (deep : 0<d) :
    count 17 b d=2 ↔ d≤forExponent b := by
  rw [←target_iff deep]
  constructor
  · intro e
    obtain ⟨x,hx,y,hy,diff⟩ := one_lt_card.mp (show 1<(options 17 b d).card by
      unfold count at e;omega)
    obtain ⟨p,u⟩ := (member (by decide : 0<17)).mp hx
    obtain ⟨q,w⟩ := (member (by decide : 0<17)).mp hy
    exact ⟨x,y,u,w,fun h => diff (h.eq_of_lt_of_lt p q)⟩
  · rintro ⟨x,y,h,i,ne⟩
    have inc : 1<count 17 b d := by
      refine one_lt_card.mpr ⟨x%17^d,?_,y%17^d,?_,ne⟩
      · exact (member (by decide : 0<17)).mpr ⟨Nat.mod_lt _ (by positivity),
          same_seen h (Nat.mod_modEq _ _)⟩
      · exact (member (by decide : 0<17)).mpr ⟨Nat.mod_lt _ (by positivity),
          same_seen i (Nat.mod_modEq _ _)⟩
    have := at_most deep b
    omega

theorem goes_down {j : ℕ} (hp : 0<p) (le : d≤j) (h : count p b d=0) :
    count p b j=0 := by
  by_contra! high
  obtain ⟨n,e⟩ := (positive hp).mp (Nat.pos_of_ne_zero high)
  have r := (positive hp).mpr (show ∃ i,Seen (p^d) b i from
    ⟨n,e.lower (Nat.pow_dvd_pow p le)⟩)
  omega

theorem half_open (b : ℕ) (d : ℕ) (survive : 0 < count 17 b d)
    (above : forExponent b < d) : count 17 b d=1 := by
  have bound := at_most (by omega : 0<d) b
  have ne := mt (exact_two (b:=b) (by omega : 0<d)).mp above.not_ge
  omega

theorem no_return {d j b : ℕ} (deep : 0<d) (le : d≤j)
    (one : count 17 b d=1) : count 17 b j≤1 := by
  have t := at_most (deep.trans_le le) b
  by_contra! h
  have paid := (exact_two (deep.trans_le le)).mp (by omega : count 17 b j=2)
  have := (exact_two deep).mpr (le.trans paid)
  omega

end Window.FixedPair
