import Thresholds
import StripeRoots

/- Composition check for the main room and Math-Workshop-Room-A.
   The k is a swap allowance. The elements of s are distinct run counts. -/
namespace Window.CrossRoom
open Window.Warning Window.Roots Finset

theorem carry {k g : ℕ} (hk : 16≤k) (missing : (places k).card+g ≤ k)
    (s : Finset ℕ) (hits : ∀ n∈s, bound k≤n.log2 ∧ Extra n k) :
    s.card+g ≤ k :=
  (Nat.add_le_add_right (early_injection hk s hits) _).trans missing

theorem local_loss {k g : ℕ} (hk : 16≤k)
    (lost : g≤Stripes.gap (Stripes.segment k k))
    (s : Finset ℕ) (hits : ∀ n∈s, bound k≤n.log2 ∧ Extra n k) :
    s.card+g ≤ k :=
  carry hk (Stripes.places_of_gap lost) s hits

theorem all_twenty_one {k : ℕ} (hk : 16≤k) (covered : Stripes.covered k)
    (s : Finset ℕ) (hits : ∀ n∈s, bound k≤n.log2 ∧ Extra n k) :
    s.card+2 ≤ k :=
  carry hk (Stripes.table_bound covered) s hits

theorem fourth {k : ℕ} (rem : k%2^53=1082027908414798)
    (s : Finset ℕ) (hits : ∀ n∈s, bound k≤n.log2 ∧ Extra n k) :
    s.card+4 ≤ k :=
  carry (by have := Nat.mod_le k (2^53);omega) (Stripes.four_missing_class rem) s hits

theorem progression (t : ℕ) :
    let k := 1082027908414798+2^53*t
    ∀ s : Finset ℕ, (∀ n∈s, bound k≤n.log2 ∧ Extra n k) → s.card+4≤k := by
  intro k s h
  apply fourth _ s h
  unfold k
  rw [Nat.add_mul_mod_self_left]
  decide

theorem concrete (s : Finset ℕ)
    (hits : ∀ n∈s, bound 1082027908414798≤n.log2 ∧ Extra n 1082027908414798) :
    s.card≤1082027908414794 := by
  have le := carry (by decide : 16≤1082027908414798) Stripes.four_missing s hits
  omega

-- When the early interval is settled, each missing root saves a slot
-- in the complete list. Keep the early test as an explicit hypothesis.
theorem whole_if {k g : ℕ} (hk : 16≤k) (missing : (places k).card+g≤k)
    (early : ∀ n, n<2^bound k → Extra n k → n=2*k+1)
    (s : Finset ℕ) (hits : ∀ n∈s, Extra n k) : s.card+g≤k+1 := by
  have u : (s.erase (2*k+1)).card+g≤k := by
    apply carry hk missing
    intro n hn
    obtain ⟨ne,mem⟩ := mem_erase.mp hn
    have h := hits n mem
    have lt := (power_iff _ _).mp h
    exact ⟨(Nat.le_log2 (by omega : n≠0)).mpr (le_of_not_gt fun low => ne (early n low h)),h⟩
  by_cases he : 2*k+1∈s
  · rw [card_erase_of_mem he] at u
    omega
  · rw [erase_eq_of_notMem he] at u
    omega

theorem outside {k : ℕ} (rem : k%4096=29)
    (s : Finset ℕ) (hits : ∀ n∈s, bound k≤n.log2 ∧ Extra n k) :
    k%32≠14 ∧ k%32≠27 ∧ s.card+2≤k := by
  obtain ⟨a,b,d⟩ := Stripes.outside rem
  exact ⟨a,b,carry (by have := Nat.mod_le k 4096;omega) d s hits⟩

end Window.CrossRoom
