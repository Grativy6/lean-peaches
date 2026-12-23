import Labels
namespace Window.Missing
open Finset Window.K Window.Warning Window.Samples

variable {k p s d L N : ℕ}

-- Use the earlier linear congruence solver to prove attainability,
-- including unboundedly many representatives in each surviving class.
theorem exact_sieve (hi : k<2*2^p) (pay : d≤2*s+2) (N : ℕ) :
    support k (p+s) d N=(first k p s d).toFinset := by
  ext r
  constructor
  · intro h
    obtain ⟨n,_,ok,rfl⟩ := support_iff.mp h
    exact List.mem_toFinset.mpr (listed hi pay ok)
  · intro h
    obtain ⟨lt,ok⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
    have rl := List.mem_range.mp lt
    have eq : route k p s r d ≠ none := by
      simp only [route,keep,decide_eq_true_eq,Nat.dvd_iff_mod_eq_zero] at ok ⊢
      rw [ite_eq_left ok]
      exact Option.some_ne_none _
    have yes : ∃ t, 2^d ∣ ways (r+stride p s*t) k := by
      by_contra! absent
      exact eq ((route_empty _ _ _ _ _ hi pay).mpr absent)
    obtain ⟨t,hit⟩ := yes
    have x := arbitrarily_late hi hit (p+s) N
    unfold stride at x rl
    rwa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt rl] at x

def census (k p s d L : ℕ) :=
  (((first k p s d).map (fun i => i%2^L)).toFinset).card

theorem evaluate (hi : k<2*2^p) (pay : d≤2*s+2) (lo : L≤p+s) (N : ℕ) :
    (support k L d N).card=census k p s d L := by
  rw [projection lo,exact_sieve hi pay,census,List.toFinset_map]

theorem thresholds (k L c d N : ℕ) (le : c≤d) :
    (support k L d N).card≤(support k L c N).card :=
  card_le_card (stronger le _ _ _)

theorem tiny (k L d N : ℕ) : (support k L d N).card≤2^L := by
  have t : support k L d N ⊆ range (2^L) := fun _ h => mem_range.mpr (small h)
  exact (card_le_card t).trans (by rw [card_range])

end Window.Missing
