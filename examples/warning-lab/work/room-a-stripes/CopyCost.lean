import DistinctAddress
import PairCharge

noncomputable section
namespace Stripes.Mass
open Finset Slide Phase Density Window.Roots

variable {b m l R J H e z n g D v t a x : ℕ}

/-- One set of parameters serves every multiplier in the window. -/
structure Window (b m l R J H e z n g D v : ℕ) : Prop where
  sizes : Sizes b m l R H J e z n g v
  start : ∀ t ≤ 2^l, Start (row b m t) b D g R

def addresses (b m g R t : ℕ) := charged (row b m t) g R
def seen (b m g R t : ℕ) := (addresses b m g R t).image (key b)

theorem reading (ctx : Window b m l R J H e z n g D v) (low : t ≤ 2^l)
    (mem : a ∈ addresses b m g R t) : Reading b m R J H a t := by
  have start := ctx.start t low
  have top := start.fits
  obtain ⟨large,inside,i,ge,hit⟩ := seed_of_charge start mem
  have high := ctx.sizes.high
  have short : J < a := by omega
  have cap := (Nat.log_mono_right top.le).trans (Nat.log_pow (by decide) R).le
  have small := (Nat.log_mono_right inside).trans cap
  have rule := Seeds.seed_precision (start.depth.trans (start.time.trans ge)) hit
  have above := ctx.sizes.limit
  refine ⟨short,inside,top,Slide.truncate short inside cap (by omega) ?_⟩
  exact rule.of_le (by omega)

theorem slot_subset (ctx : Window b m l R J H e z n g D v) (low : t ≤ 2^l) :
    seen b m g R t ⊆ slots b := by
  intro i mem
  obtain ⟨a,h,rfl⟩ := mem_image.mp mem
  have get := reading ctx low h
  exact belongs (to_budget ctx.sizes) (to_depth ctx.sizes) get
    (no_sample (to_spacing ctx.sizes) get)

theorem no_collision (ctx : Window b m l R J H e z n g D v) (low : t ≤ 2^l) :
    Set.InjOn (key b) (addresses b m g R t) := by
  intro x hx y hy eq
  have left := reading ctx low hx
  have right := reading ctx low hy
  exact separate (to_budget ctx.sizes) (to_depth ctx.sizes) left right
    (no_sample (to_spacing ctx.sizes) left) (no_sample (to_spacing ctx.sizes) right) eq

def added (b m t : ℕ) := (deficit (row b m t) - deficit b)/2

theorem accounting (ctx : Window b m l R J H e z n g D v) (low : t ≤ 2^l) :
    deficit (row b m t) = deficit b+2*added b m t ∧
    added b m t ≤ (seen b m g R t).card := by
  obtain ⟨p,le,eq⟩ := pair_charge (ctx.start t low)
  change deficit (row b m t)=deficit b+2*p at eq
  have same : added b m t=p := by unfold added;omega
  rw [same,seen,card_image_of_injOn (no_collision ctx low)]
  exact ⟨eq,le⟩

theorem per_input (ctx : Window b m l R J H e z n g D v) (low : t ≤ 2^l) :
    ∃ p ≤ (places b).card-b%2, deficit (row b m t)=deficit b+2*p := by
  obtain ⟨eq,le⟩ := accounting ctx low
  exact ⟨_,le.trans ((card_le_card (slot_subset ctx low)).trans (slot_count b).le),eq⟩

/-- One old slot can be charged by at most n-1 different t.
    Choose witnesses only inside this one slot. -/
theorem per_slot (ctx : Window b m l R J H e z n g D v) (x : ℕ) :
    ((Icc 1 (2^l)).filter fun t => x ∈ seen b m g R t).card ≤ n-1 := by
  let s := (Icc 1 (2^l)).filter fun t => x ∈ seen b m g R t
  have low (t : ℕ) (mem : t ∈ s) : t ≤ 2^l := (mem_Icc.mp (mem_filter.mp mem).1).2
  have pick (t : ℕ) (mem : t ∈ s) : ∃ a ∈ addresses b m g R t, key b a=x :=
    mem_image.mp (mem_filter.mp mem).2
  choose! f good using pick
  have data (t : ℕ) (mem : t ∈ s) := reading ctx (low _ mem) (good _ mem).1
  have safe (t : ℕ) (mem : t ∈ s) := no_sample (to_spacing ctx.sizes) (data _ mem)
  have budget := to_budget ctx.sizes
  have cut := to_depth ctx.sizes
  change s.card ≤ n-1
  by_cases empty : s=∅
  · simp [empty]
  obtain ⟨t,ht⟩ := ne_empty_iff_nonempty.mp empty
  have pos := positive (old_root budget.start (data t ht) (safe t ht) cut.takes cut.costs)
    (by have := cut.classes;omega)
  have bound := one_group pos budget cut low data safe
    (fun _ i _ j => (good _ i).2.trans (good _ j).2.symm)
  omega

end Stripes.Mass
