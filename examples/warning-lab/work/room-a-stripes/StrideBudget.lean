import StrideWindow

noncomputable section
namespace Stripes.Stride
open Finset Slide Phase Density Mass Filter

variable {b m L w R H J e z n g D v t a : ℕ} {s : Finset ℕ}

theorem included (ctx : Strip b m L w R H J e z n g D v) (low : t ≤ 2^L) :
    seen b m g R t ⊆ slots b := by
  intro i mem
  obtain ⟨a,h,rfl⟩ := mem_image.mp mem
  have get := charge ctx low h
  exact belongs (local_budget ctx.read) (steps ctx.read) get (under ctx.read get)

theorem injective (ctx : Strip b m L w R H J e z n g D v) (low : t ≤ 2^L) :
    Set.InjOn (key b) (addresses b m g R t) := by
  intro x hx y hy eq
  have left := charge ctx low hx
  have right := charge ctx low hy
  exact separate (local_budget ctx.read) (steps ctx.read) left right
    (under ctx.read left) (under ctx.read right) eq

theorem account (ctx : Strip b m L w R H J e z n g D v) (low : t ≤ 2^L) :
    deficit (row b m t)=deficit b+2*added b m t ∧
    added b m t ≤ (seen b m g R t).card := by
  obtain ⟨p,le,eq⟩ := pair_charge (ctx.start t low)
  change deficit (row b m t)=deficit b+2*p at eq
  have same : added b m t=p := by unfold added;omega
  rw [same,seen,card_image_of_injOn (injective ctx low)]
  exact ⟨eq,le⟩

theorem limit_slot (ctx : Strip b m L w R H J e z n g D v)
    (small : ∀ t ∈ s, t ≤ 2^L) (close : Narrow s w) (x : ℕ) :
    (s.filter fun t => x ∈ seen b m g R t).card ≤ n-1 := by
  let S := s.filter fun t => x ∈ seen b m g R t
  have inSet (i : ℕ) (mem : i ∈ S) : i ∈ s := (mem_filter.mp mem).1
  have low (i : ℕ) (mem : i ∈ S) : i ≤ 2^L := small i (inSet i mem)
  have pick (i : ℕ) (mem : i ∈ S) : ∃ a ∈ addresses b m g R i, key b a=x :=
    mem_image.mp (mem_filter.mp mem).2
  choose! f good using pick
  have data (i : ℕ) (hi : i ∈ S) := charge ctx (low _ hi) (good _ hi).1
  have near : Narrow S w := fun i hi j hj => close i (inSet i hi) j (inSet j hj)
  have count := group_limit ctx.read low near data
    (fun _ hi _ hj => (good _ hi).2.trans (good _ hj).2.symm)
  change S.card ≤ n-1
  omega

theorem cluster (ctx : Strip b m L w R H J e z n g D v)
    (small : ∀ t ∈ s, t ≤ 2^L) (close : Narrow s w) :
    (∑ t ∈ s, added b m t) ≤ (n-1)*available b := by
  let f (t x : ℕ) := if x ∈ seen b m g R t then 1 else 0
  have each (t : ℕ) (ht : t ∈ s) : added b m t ≤ ∑ x ∈ slots b, f t x := by
    have low := small _ ht
    have same : (slots b).filter (fun x => x ∈ seen b m g R t) = seen b m g R t := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun hit => included ctx low hit)
    have eq := congrArg card same
    rw [card_filter] at eq
    exact (account ctx low).2.trans eq.ge
  have later (x : ℕ) (_ : x ∈ slots b) :
      (∑ t ∈ s, f t x) ≤ n-1 := by
    have := limit_slot ctx small close x
    rw [card_filter] at this
    exact this
  apply (sum_le_sum each).trans
  rw [sum_comm]
  apply (sum_le_sum later).trans
  rw [sum_const,smul_eq_mul,slot_count,mul_comm]
  exact le_rfl

def priceCap (b : ℕ) := (6*b+1)*available b

/-- Every input in the expanded region obeys the same absolute and
    parity bounds. Every sufficiently short subinterval anywhere
    inside has a fixed total pair budget. -/
theorem bound (room : reserve b m ^2 < m) (small : w ≤ L)
    (fit : L+w+8*reserve b m ≤ m) :
    (∀ t ≤ 2^L, deficit (row b m t)=deficit b+2*added b m t ∧
      added b m t ≤ available b) ∧
    ∀ s : Finset ℕ, (∀ t ∈ s, t ≤ 2^L) → Narrow s w →
      (∑ t ∈ s, added b m t) ≤ priceCap b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ctx⟩ := setup room small fit
  constructor
  · intro t ht
    obtain ⟨eq,paid⟩ := account ctx ht
    exact ⟨eq,paid.trans ((card_le_card (included ctx ht)).trans (slot_count b).le)⟩
  · intro s low close
    have := cluster ctx low close
    rwa [ctx.read.many,show 6*b+2-1=6*b+1 by omega] at this

theorem single (room : reserve b m ^2 < m) (fit : L+8*reserve b m ≤ m)
    (low : t ≤ 2^L) :
    deficit (row b m t)=deficit b+2*added b m t ∧ added b m t ≤ available b :=
  (bound room (Nat.zero_le L) (by simpa using fit)).1 t low

end Stripes.Stride
