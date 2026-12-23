import BandsLive

namespace Window.Rung
open Window.K Window.Warning Window.Census Window.Samples

-- One search over row indices and stages. We do not claim that
-- distinct indices have distinct values of n.
def candidates (k B J : ℕ) :=
  (seeds k B).flatMap fun s => (List.range (J+1)).map fun j => (lift k s j).r

theorem slots (k B J : ℕ) :
    (candidates k B J).length = (seeds k B).length*(J+1) := by
  suffices ∀ L : List Seed, (L.flatMap fun s =>
      (List.range (J+1)).map fun j => (lift k s j).r).length = L.length*(J+1) from this _
  intro L
  induction L with
  | nil => simp
  | cons h t ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem any_stage {k B c n : ℕ} (hk : 2 ≤ k) (ok : forest k B 0 = some c)
    (early : B ≤ 2*k) (hit : Extra n k) :
    ∃ s ∈ seeds k B, ∃ j, n=(lift k s j).r :=
  all_hits hk ok hit (dvd_trans (Nat.pow_dvd_pow _ early) (halfway_divides _ _ hit))

theorem recorded {k B c n J : ℕ} (hk : 2 ≤ k) (ok : forest k B 0 = some c)
    (high : 2^B ∣ ways n k) (hit : Extra n k) (lt : n < 2^(k.log2+precision J)) :
    n ∈ candidates k B J := by
  obtain ⟨ready,_,cover⟩ := complete (by omega : 0<k) ok
  obtain ⟨s,mem,fit⟩ := cover n high
  have upper : n < edge k s J := by
    rw [edge_eq]
    exact lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨j,le,e⟩ := occurs_before hk (ready _ mem).1 fit hit J upper
  exact List.mem_flatMap.mpr ⟨s,mem,List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le le),e.symm⟩⟩

theorem covers {k B c n J : ℕ} (hk : 2 ≤ k) (ok : forest k B 0 = some c)
    (early : B ≤ 2*k) (hit : Extra n k) (lt : n < 2^(k.log2+precision J)) :
    n ∈ candidates k B J :=
  recorded hk ok (dvd_trans (Nat.pow_dvd_pow _ early) (halfway_divides _ _ hit)) hit lt

theorem sparse {k B c J : ℕ} (hk : 2 ≤ k) (ok : forest k B 0 = some c)
    (s : Finset ℕ) (claims : ∀ n ∈ s, n < 2^(k.log2+precision J) ∧
      2^B ≤ ways n k ∧ Extra n k) :
    s.card ≤ (seeds k B).length*(J+1) := by
  rw [←slots]
  apply le_trans _ (List.toFinset_card_le _)
  apply Finset.card_le_card
  intro n hn
  obtain ⟨lt,lb,h⟩ := claims n hn
  obtain ⟨_,d,e⟩ := (power_iff _ _).mp h
  rw [e] at lb
  refine List.mem_toFinset.mpr (recorded hk ok ?_ h lt)
  rw [e]
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp lb)

def truePower (k n : ℕ) :=
  let u := (along n k).2
  decide (k < n ∧ u = 2^u.log2)

theorem actual (k n : ℕ) : truePower k n = true ↔ Extra n k := by
  simp only [truePower,along_exact,decide_eq_true_eq,power_iff]
  apply and_congr_right
  intro _
  exact ⟨fun h => ⟨_,h⟩,fun ⟨e,h⟩ => by rw [h,Nat.log2_two_pow]⟩

theorem finite_equivalence {k B c J n : ℕ} (hk : 2 ≤ k) (ok : forest k B 0 = some c)
    (early : B ≤ 2*k) (lt : n < 2^(k.log2+precision J)) :
    Extra n k ↔ n ∈ (candidates k B J).filter (truePower k) := by
  rw [List.mem_filter,actual]
  exact ⟨fun h => ⟨covers hk ok early h lt,h⟩,And.right⟩

theorem beyond_every_stage {k B c : ℕ} (hk : 2 ≤ k) (ok : forest k B 0 = some c)
    (early : B ≤ 2*k) :
    (∀ n, Extra n k → n=2*k+1) ↔
      ∀ s ∈ seeds k B, ∀ j, truePower k (lift k s j).r = true → (lift k s j).r=2*k+1 := by
  constructor
  · exact fun h s _ j t => h _ ((actual _ _).mp t)
  · intro f n h
    obtain ⟨s,mem,j,e⟩ := any_stage hk ok early h
    rw [e] at h ⊢
    exact f s mem j ((actual _ _).mpr h)

end Window.Rung
