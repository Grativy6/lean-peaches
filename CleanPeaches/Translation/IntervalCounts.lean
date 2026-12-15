module
public import CleanPeaches.Translation.Coverage
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Requirements are links on a line. Every nonempty contiguous interval
is a possible alternative. Count the intervals contained in a kept set. -/
@[expose] public section
namespace CleanPeaches.Withdrawals.Line
open Finset

def tri (n : ℕ) := n*(n+1)/2

theorem twice (n : ℕ) : 2*tri n = n*(n+1) := by
  unfold tri
  have h : 2 ∣ n*(n+1) := by
    rcases Nat.even_or_odd n with ⟨a,h⟩|⟨a,h⟩
    · exact dvd_mul_of_dvd_left ⟨a, by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨a+1,by omega⟩ _
  exact Nat.mul_div_cancel' h

theorem step (n : ℕ) : tri (n+1) = tri n + (n+1) := by
  nlinarith only [twice n,twice (n+1)]

def pairs (A : Finset ℕ) := (A ×ˢ A).filter fun p => p.1 ≤ p.2

theorem pairs_card (A : Finset ℕ) : (pairs A).card = tri A.card := by
  let R := (pairs A).image (fun p => (p.2,p.1))
  have cr : R.card = (pairs A).card := by
    apply card_image_of_injective
    intro x y h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have r (x y : ℕ) : (x,y) ∈ R ↔ y ∈ A ∧ x ∈ A ∧ y ≤ x := by
    constructor
    · intro h
      obtain ⟨⟨z,w⟩,hz,hw⟩ := mem_image.mp h
      simp only [Prod.mk.injEq] at hw
      simp only [pairs,mem_filter,mem_product] at hz
      exact ⟨hw.2 ▸ hz.1.1,hw.1 ▸ hz.1.2,by omega⟩
    rintro ⟨p,q,le⟩
    exact mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨p,q⟩,le⟩,rfl⟩
  have all : pairs A ∪ R = A ×ˢ A := by
    ext ⟨x,y⟩
    rw [mem_union,r]
    simp only [pairs,mem_filter,mem_product]
    rcases le_total x y with e|e <;> tauto
  have both : pairs A ∩ R = A.image (fun i => (i,i)) := by
    ext ⟨x,y⟩
    rw [mem_inter,r]
    simp only [pairs,mem_filter,mem_product,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx,_⟩,p⟩,_,_,q⟩
      exact ⟨x,hx,rfl,by omega⟩
    rintro ⟨i,h,rfl,rfl⟩
    exact ⟨⟨⟨h,h⟩,le_rfl⟩,h,h,le_rfl⟩
  have eq := card_union_add_card_inter (pairs A) R
  rw [all,both,cr,card_product,card_image_of_injective _
    (show Function.Injective (fun i : ℕ => (i,i)) from fun _ _ h => congrArg Prod.fst h)] at eq
  nlinarith only [eq,twice A.card]

def intervals (A : Finset ℕ) : Log ℕ := (pairs A).image (fun p => Icc p.1 p.2)
def universeAt (n : ℕ) := intervals (Finset.range n)

theorem count (A : Finset ℕ) : (intervals A).card = tri A.card := by
  rw [← pairs_card]
  apply card_image_of_injOn
  intro x hx y hy eq
  change Icc x.1 x.2 = Icc y.1 y.2 at eq
  have xy := (mem_filter.mp hx).2
  have yz := (mem_filter.mp hy).2
  have a : x.1 ∈ Icc y.1 y.2 := eq ▸ (mem_Icc.mpr ⟨le_rfl,xy⟩ : x.1 ∈ Icc x.1 x.2)
  have b : y.1 ∈ Icc x.1 x.2 := eq.symm ▸ (mem_Icc.mpr ⟨le_rfl,yz⟩ : y.1 ∈ Icc y.1 y.2)
  have c : x.2 ∈ Icc y.1 y.2 := eq ▸ (mem_Icc.mpr ⟨xy,le_rfl⟩ : x.2 ∈ Icc x.1 x.2)
  have d : y.2 ∈ Icc x.1 x.2 := eq.symm ▸ (mem_Icc.mpr ⟨yz,le_rfl⟩ : y.2 ∈ Icc y.1 y.2)
  exact Prod.ext (le_antisymm (mem_Icc.mp b).1 (mem_Icc.mp a).1)
    (le_antisymm (mem_Icc.mp c).2 (mem_Icc.mp d).2)

variable {n : ℕ} {I S : Finset ℕ}

theorem interval_iff : I ∈ universeAt n ↔ ∃ l r, l ≤ r ∧ r < n ∧ I = Icc l r := by
  simp only [universeAt,intervals,pairs,mem_image,mem_filter,mem_product,mem_range]
  constructor
  · rintro ⟨⟨l,r⟩,⟨⟨_,h⟩,le⟩,eq⟩
    exact ⟨l,r,le,h,eq.symm⟩
  rintro ⟨l,r,le,h,rfl⟩
  exact ⟨(l,r),⟨⟨le.trans_lt h,h⟩,le⟩,rfl⟩

theorem max_count (n : ℕ) (S : Finset ℕ) :
    (live (universeAt n) S).card ≤ tri S.card := by
  rw [← count]
  apply card_le_card
  intro I h
  obtain ⟨m,s⟩ := hit.mp h
  obtain ⟨l,r,le,_,rfl⟩ := interval_iff.mp m
  exact mem_image.mpr ⟨(l,r),mem_filter.mpr ⟨mem_product.mpr
    ⟨s (mem_Icc.mpr ⟨le_rfl,le⟩),s (mem_Icc.mpr ⟨le,le_rfl⟩)⟩,le⟩,rfl⟩

theorem inside_count (h : I ∈ universeAt n) :
    (live (universeAt n) I).card = tri I.card := by
  refine le_antisymm (max_count _ _) ?_
  rw [← count]
  apply card_le_card
  obtain ⟨l,r,_,top,rfl⟩ := interval_iff.mp h
  intro J h
  obtain ⟨⟨x,y⟩,ok,rfl⟩ := mem_image.mp h
  simp only [pairs,mem_filter,mem_product,mem_Icc] at ok
  exact hit.mpr ⟨interval_iff.mpr ⟨x,y,ok.2,by omega,rfl⟩,
    fun i hi => by simp only [mem_Icc] at hi ⊢;omega⟩

end CleanPeaches.Withdrawals.Line
