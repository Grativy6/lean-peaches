import Crossing
import Fork46

namespace Window.FalseRows
open Window.K Window.Warning
open Window.Missing Window.Samples
open Finset

def separate := ∀ x y : ℕ, Extra x 46 → Extra y 46 → x≠93 → y≠93 →
  x%512=y%512 → x=y

def name (n : ℕ) := if n=93 then 512 else n%512
def actual (xs : List ℕ) := xs.Nodup ∧ ∀ x ∈ xs, Extra x 46

theorem cap_with (sep : separate) (xs : List ℕ) (h : actual xs) :
    xs.length≤45 := by
  have names : xs.map name ⊆ 512::roster := by
    intro a ha
    obtain ⟨n,m,rfl⟩ := List.mem_map.mp ha
    rw [name,List.mem_cons]
    split
    · exact Or.inl rfl
    · exact Or.inr (genuine (h.2 _ m))
  have inj : (xs.map name).Nodup := by
    refine List.Nodup.map_on ?_ h.1
    intro x hx y hy eq
    unfold name at eq
    split_ifs at eq <;> try omega
    exact sep x y (h.2 _ hx) (h.2 _ hy) (by assumption) (by assumption) eq
  have bound := inj.length_le_of_subset names
  rw [List.length_map,List.length_cons,exact_roster.2.1] at bound
  exact bound

-- This part uses the original large-row estimates in Lean.
-- The common implication above states its dependency explicitly.
open Window.Roots Window.Slots
set_option exponentiation.threshold 150000

theorem paid {n : ℕ} (h : Extra n 46) (ne : n≠93) :
    bound 46 ≤ n.log2 ∧ 2^(depth 46+16) ∣ ways n 46 := by
  have a : 2^131075 ≤ n := le_of_not_gt fun l => ne ((finite46 _ l).mp h)
  have hn := (Nat.two_pow_pos _).trans_le a
  have bn := (Nat.le_log2 hn.ne').mpr a
  obtain ⟨_,p,e⟩ := (power_iff _ _).mp h
  have b := above 46 (by decide) n
  rw [e] at b
  have c := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (a.trans_lt b)
  have := new_cost
  rw [e]
  exact ⟨by omega, Nat.pow_dvd_pow _ (by omega)⟩

theorem near {x y : ℕ} (a : 2^(depth 46+16) ∣ ways x 46)
    (b : 2^(depth 46+16) ∣ ways y 46) (e : x%512=y%512) :
    x ≡ y [MOD 2^depth 46] := by
  have sub := Nat.pow_dvd_pow 2 (show 16≤depth 46+16 by omega)
  have ha := dvd_trans sub a
  have hb := dvd_trans sub b
  have same : x%2^13=y%2^13 := by
    have i : Set.InjOn (fun n => n%2^9) (↑(support 46 13 16 0) : Set ℕ) := by
      apply card_image_iff.mp
      rw [←projection (by decide),width13 le_rfl,at46 (by decide),
        Window.Missing.count46.1,Window.Missing.count46.2.2.1]
    exact i (support_iff.mpr ⟨_,Nat.zero_le _,ha,rfl⟩) (support_iff.mpr ⟨_,Nat.zero_le _,hb,rfl⟩)
      (by simp only [Nat.mod_mod_of_dvd _ (by decide : 2^9 ∣ 2^13)]; exact e)
  obtain ⟨v,cellX⟩ := deep_cell _ ha
  have cap := (unpack cellX).2.1
  have sub' := Nat.pow_dvd_pow 2 (show v+depth 46≤depth 46+16 by omega)
  have eq := (translated cellX rfl same.symm (depth 46)).mp
    ((Nat.mod_eq_zero_of_dvd (dvd_trans sub' a)).trans (Nat.mod_eq_zero_of_dvd (dvd_trans sub' b)).symm)
  exact low_places (by omega) eq

theorem distinct : separate := by
  intro x y hx hy nx ny eq
  obtain ⟨lx,a⟩ := paid hx nx
  obtain ⟨ly,b⟩ := paid hy ny
  have close := near a b eq
  rcases lt_trichotomy x y with l|l|l
  · exact (earlier_suffix (by decide) hx hy lx l close).elim
  · exact l
  · exact (earlier_suffix (by decide) hy hx ly l close.symm).elim

end Window.FalseRows
