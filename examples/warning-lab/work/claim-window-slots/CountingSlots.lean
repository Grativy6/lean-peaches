import SameEnding

noncomputable section
namespace Window.Slots
open Window.K Window.Warning Window.Rung Window.Difference Window.Settling Window.Census Finset

-- A finite certificate. A complete set of disjoint stable endings gives
-- both the roots and the partition of every sufficiently late hit.
structure Table (k B : ℕ) (S : Finset Seed) : Prop where
  size : S.card=k
  apart : Apart k S
  good : ∀ a∈S, Live k a ∧ a.v ≤ B
  cover : ∀ n, 2^B ∣ ways n k → ∃ a∈S, Fits k a n

theorem from_search {k B c : ℕ} (hk : 0<k) (ok : forest k B 0=some c)
    (count : (seeds k B).toFinset.card=k) (disjoint : Apart k (seeds k B).toFinset) :
    Table k B (seeds k B).toFinset := by
  obtain ⟨ready,_,all⟩ := complete hk ok
  refine ⟨count,disjoint,fun a ha => ready a (List.mem_toFinset.mp ha),?_⟩
  intro n h
  obtain ⟨s,hs,fit⟩ := all n h
  exact ⟨s,List.mem_toFinset.mpr hs,fit⟩

theorem order_three {s : Finset ℕ} (h : 2<s.card) :
    ∃ x∈s, ∃ y∈s, ∃ z∈s, x<y ∧ y<z := by
  obtain ⟨x,hx,y,hy,z,hz,a,b,c⟩ := two_lt_card.mp h
  rcases lt_or_gt_of_ne a with xy|yx
  · rcases lt_or_gt_of_ne c with yz|zy
    · exact ⟨x,hx,y,hy,z,hz,xy,yz⟩
    rcases lt_or_gt_of_ne b with xz|zx
    · exact ⟨x,hx,z,hz,y,hy,xz,zy⟩
    · exact ⟨z,hz,x,hx,y,hy,zx,xy⟩
  rcases lt_or_gt_of_ne b with xz|zx
  · exact ⟨y,hy,x,hx,z,hz,yx,xz⟩
  rcases lt_or_gt_of_ne c with yz|zy
  · exact ⟨y,hy,z,hz,x,hx,yz,zx⟩
  · exact ⟨z,hz,y,hy,x,hx,zy,yx⟩

theorem per_seed {k B U : ℕ} {S : Finset Seed} (hk : 16≤k) (table : Table k B S)
    (pay : Paid k B U) (s : Seed) (mem : s∈S) (rows : Finset ℕ)
    (all : ∀ n∈rows, U≤n.log2 ∧ Extra n k ∧ Fits k s n) : rows.card ≤ 2 := by
  obtain ⟨R,card,zeros⟩ := roots_of_seeds (k:=k) (by omega) S
    (fun a ha => (table.good a ha).1) table.apart
  by_contra! more
  obtain ⟨x,hx,y,hy,z,hz,xy,yz⟩ := order_three more
  obtain ⟨ux,l,fx⟩ := all x hx
  obtain ⟨_,r,fy⟩ := all y hy
  obtain ⟨_,t,fz⟩ := all z hz
  obtain ⟨ok,low⟩ := table.good _ mem
  exact triple hk (card.trans table.size) zeros ok low (pay.later hk ux)
    xy yz l r t fx fy fz

theorem tail_bound {k B U : ℕ} {S : Finset Seed} (hk : 16≤k) (table : Table k B S)
    (pay : Paid k B U) (rows : Finset ℕ) (all : ∀ n∈rows, U≤n.log2 ∧ Extra n k) :
    rows.card ≤ 2*k := by
  have pick (n : ℕ) : ∃ a : Seed, n∈rows → a∈S ∧ Fits k a n := by
    by_cases mem : n∈rows
    · obtain ⟨u,hit⟩ := all n mem
      have d := pay.fee.trans (u.trans (Nat.le_mul_of_pos_left n.log2 (by omega : 0<k)))
      obtain ⟨a,ha,fit⟩ := table.cover n (at_hit hit (by omega))
      exact ⟨a,fun _ => ⟨ha,fit⟩⟩
    · exact ⟨⟨0,0,0⟩,fun h => (mem h).elim⟩
  choose f ok using pick
  rw [←table.size]
  apply card_le_mul_card_image_of_maps_to (f:=f) (fun n h => (ok n h).1)
  intro s mem
  apply per_seed hk table pay s mem
  intro n hn
  obtain ⟨u,e⟩ := mem_filter.mp hn
  exact ⟨(all n u).1,(all n u).2,e ▸ (ok n u).2⟩

theorem total_bound {k B U : ℕ} {S : Finset Seed} (hk : 16≤k) (table : Table k B S)
    (pay : Paid k B U) (past : ∀ n, Extra n k → n≠2*k+1 → U≤n.log2)
    (rows : Finset ℕ) (all : ∀ n∈rows, Extra n k) : rows.card ≤ 2*k+1 := by
  have le : (rows.erase (2*k+1)).card ≤ 2*k := by
    apply tail_bound hk table pay
    intro n hn
    obtain ⟨ne,mem⟩ := mem_erase.mp hn
    exact ⟨past _ (all n mem) ne,all n mem⟩
  by_cases h : 2*k+1 ∈ rows
  · rw [card_erase_of_mem h] at le
    omega
  · rw [erase_eq_of_notMem h] at le
    omega

end Window.Slots
