import UniformScale
noncomputable section
namespace Window.Slots
open Window.Warning Window.Settling Window.Cover Window.Difference Finset

-- Choose the earliest two and the latest of three hits in one suffix.
-- The earliest one alone supplies both the algebraic roots and a
-- nonzero slope at the needed precision.
theorem no_three {k x y z : ℕ} (hk : 16≤k) (xy : x<y) (yz : y<z)
    (hx : Extra x k) (hy : Extra y k) (hz : Extra z k) (large : level k≤x.log2)
    (p : x ≡ y [MOD 2^depth k]) (q : y ≡ z [MOD 2^depth k]) : False := by
  have two : 2≤k := by omega
  have lo := (funded hk).trans large
  obtain ⟨R,full,zeros⟩ := earned_roots two hx lo
  have lower := farther two xy hx hy lo p
  have upper := farther two yz hy hz (lo.trans (logarithms hx xy.le)) q
  have near := extend two (xy.trans yz).le hx hz lo (p.trans q)
  exact no_far_pair hk full zeros hx hz ((uniform hk).later hk large) near
    ((Nat.mul_le_mul_left (k-1) lower).trans upper)

theorem per_suffix {k : ℕ} (hk : 16≤k) (s : Finset ℕ)
    (all : ∀ n∈s, level k≤n.log2 ∧ Extra n k)
    (agree : ∀ x∈s, ∀ y∈s, x ≡ y [MOD 2^depth k]) : s.card≤2 := by
  by_contra! bad
  obtain ⟨x,hx,y,hy,z,hz,xy,yz⟩ := order_three bad
  exact no_three hk xy yz (all _ hx).2 (all _ hy).2 (all _ hz).2 (all _ hx).1
    (agree _ hx _ hy) (agree _ hy _ hz)

-- No search, root count, or stopping certificate is assumed.
theorem tail {k : ℕ} (hk : 16≤k) (s : Finset ℕ)
    (all : ∀ n∈s, level k≤n.log2 ∧ Extra n k) : s.card≤2*k := by
  have two : 2≤k := by omega
  have label (n : ℕ) : ∃ a : End, n∈s → a∈atlas k (ask k) 0 ∧ Fits a n := by
    by_cases mem : n∈s
    · obtain ⟨lo,h⟩ := all n mem
      obtain ⟨a,mem,fit⟩ := mark two h ((funded hk).trans lo)
      exact ⟨a,fun _ => ⟨mem,fit⟩⟩
    · exact ⟨(0,0),fun h => (mem h).elim⟩
  choose f ok using label
  apply le_trans _ (Nat.mul_le_mul_left 2 (atlas_bound k (ask k) 0 (by omega)))
  apply card_le_mul_card_image_of_maps_to (f:=f) (fun n mem => (ok n mem).1)
  intro a ha
  apply per_suffix hk _ (fun n mem => all _ (mem_filter.mp mem).1)
  intro x hx y hy
  obtain ⟨u,e⟩ := mem_filter.mp hx
  obtain ⟨v,g⟩ := mem_filter.mp hy
  exact suffix two ha (e ▸ (ok x u).2) (g ▸ (ok y v).2)

theorem half_and_tail {k : ℕ} (hk : 16≤k)
    (first : ∀ n, Extra n k → n<2^level k → n=2*k+1)
    (s : Finset ℕ) (all : ∀ n∈s, Extra n k) : s.card≤2*k+1 := by
  have bound : (s.erase (2*k+1)).card≤2*k := by
    apply tail hk
    intro n mem
    obtain ⟨ne,hn⟩ := mem_erase.mp mem
    have h := all _ hn
    have lt := (power_iff _ _).mp h
    exact ⟨(Nat.le_log2 (by omega : n≠0)).mpr (le_of_not_gt (fun p => ne (first n h p))),h⟩
  by_cases h : 2*k+1 ∈ s
  · rw [card_erase_of_mem h] at bound
    omega
  · rw [erase_eq_of_notMem h] at bound
    omega

end Window.Slots
