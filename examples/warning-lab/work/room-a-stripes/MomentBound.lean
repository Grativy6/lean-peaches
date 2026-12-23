import OrderTwo
import Mathlib.Tactic.Linarith

namespace Stripes.Parity
open Finset

def price (b u : ℕ → ℕ) (n i : ℕ) := b i + n*u i

def Wins (s : Finset ℕ) (b u : ℕ → ℕ) (n i : ℕ) :=
  i ∈ s ∧ ∀ j ∈ s, j ≠ i → price b u n i < price b u n j

/-- Each tie permanently eliminates at least one line. No more than
    card(s)-1 consecutive integer inputs can all have a tied minimum. -/
theorem untied {s : Finset ℕ} {b u : ℕ → ℕ} (nonempty : s.Nonempty)
    (diff : Set.InjOn u s) (start : ℕ) :
    ∃ n i, start ≤ n ∧ n < start+s.card ∧ Wins s b u n i := by
  induction s using Finset.strongInductionOn generalizing start with
  | _ s ih =>
    obtain ⟨i,mem,least⟩ := exists_min_image s (price b u start) nonempty
    by_cases single : Wins s b u start i
    · exact ⟨start,i,le_rfl,Nat.lt_add_of_pos_right (card_pos.mpr nonempty),single⟩
    unfold Wins at single
    rw [and_iff_right mem] at single
    push Not at single
    obtain ⟨j,jmem,ne,le⟩ := single
    have slopes : u i ≠ u j := fun h => ne (diff mem jmem h).symm
    have pair : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ price b u start x = price b u start y ∧
        u y < u x := by
      have eq := le_antisymm (least j jmem) le
      rcases slopes.lt_or_gt with h|h
      · exact ⟨j,jmem,i,mem,ne,eq.symm,h⟩
      · exact ⟨i,mem,j,jmem,ne.symm,eq,h⟩
    obtain ⟨x,hx,y,hy,neq,tie,faster⟩ := pair
    have incl : (↑(s.erase x) : Set ℕ) ⊆ s := fun _ h => (mem_erase.mp h).2
    have other := mem_erase.mpr ⟨neq.symm,hy⟩
    obtain ⟨n,m,after,endAt,hm,best⟩ :=
      ih (s.erase x) (erase_ssubset hx) ⟨y,other⟩ (diff.mono incl) (start+1)
    rw [card_erase_of_mem hx] at endAt
    have := card_pos.mpr nonempty
    refine ⟨n,m,by omega,by omega,(mem_erase.mp hm).2,?_⟩
    intro a ha am
    by_cases ax : a=x
    · subst a
      have less : price b u n y < price b u n x := by
        unfold price at tie ⊢
        nlinarith
      by_cases eq : y=m
      · rwa [← eq]
      exact (best y other eq).trans less
    exact best a (mem_erase.mpr ⟨ax,ha⟩) am

/-- Model after clearing the odd denominators of each positive moment.
    Terms outside the selected prefix representatives are in rest. -/
structure Moments (s : Finset ℕ) (b u : ℕ → ℕ) (d μ L : ℕ) where
  diff : Set.InjOn u s
  pos : ∀ i ∈ s, 0 < u i
  base : ∃ i ∈ s, b i = 0 ∧ u i ≤ d
  terms : ℕ → ℕ → ℤ
  rest : ℕ → ℤ
  order : ∀ n > 0, ∀ i ∈ s, OrderTwo (price b u n i) (terms n i)
  small : ∀ n > 0, ∀ h ≤ μ, (∀ i ∈ s, h ≤ price b u n i) → (2:ℤ)^(h+1) ∣ rest n
  low : ∀ n > 0, (2:ℤ)^μ ∣ (∑ i ∈ s, terms n i) + rest n
  last : 0 < L → ¬ (2:ℤ)^(μ+1) ∣ (∑ i ∈ s, terms L i) + rest L

namespace Moments
variable {s : Finset ℕ} {b u : ℕ → ℕ} {d μ L : ℕ}

theorem winner (c : Moments s b u d μ L) {n i : ℕ} (positive : 0 < n)
    (first : Wins s b u n i) : μ ≤ price b u n i ∧ L ≤ n := by
  have least (j : ℕ) (mem : j ∈ s) : price b u n i ≤ price b u n j := by
    by_cases h : j=i
    · exact h.symm ▸ le_rfl
    · exact (first.2 j mem h).le
  have upper : μ ≤ price b u n i := by
    by_contra! lt
    have all : (2:ℤ)^(price b u n i+1) ∣ ∑ j ∈ s.erase i, c.terms n j := by
      apply dvd_sum
      intro j hj
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      exact dvd_trans (pow_dvd_pow _ (first.2 j mem ne)) (c.order n positive j mem).lower
    have o := ((c.order n positive i first.1).add all).add (c.small n positive _ lt.le least)
    rw [add_sum_erase s _ first.1] at o
    exact lt.not_ge (o.le (c.low n positive))
  refine ⟨upper,?_⟩
  by_contra! more
  have large (j : ℕ) (mem : j ∈ s) : μ < price b u L j := by
    have p := upper.trans (least j mem)
    exact p.trans_lt (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right more (c.pos j mem)) _)
  have lp := positive.trans more
  apply c.last lp
  apply dvd_add
  · apply dvd_sum
    intro j mem
    exact dvd_trans (pow_dvd_pow _ (large j mem)) (c.order L lp j mem).lower
  · exact c.small L lp μ le_rfl (fun j mem => (large j mem).le)

theorem ceiling (c : Moments s b u d μ L) : μ ≤ d*s.card ∧ L ≤ s.card := by
  obtain ⟨j,mem,initial,slope⟩ := c.base
  obtain ⟨n,i,pos,le,win⟩ := untied (b:=b) ⟨j,mem⟩ c.diff 1
  obtain ⟨order,last⟩ := c.winner pos win
  have cap : n ≤ s.card := by omega
  have probe : μ ≤ price b u n j := by
    by_cases same : j=i
    · rwa [same]
    exact order.trans (win.2 _ mem same).le
  rw [price,initial,zero_add,mul_comm] at probe
  exact ⟨probe.trans (Nat.mul_le_mul slope cap),last.trans cap⟩

end Moments
end Stripes.Parity
