import ArbitraryShift
noncomputable section
namespace Window.Derivative
open scoped Classical
open Finset Window.K Window.Roots Window.Settling Window.Missing

def peak (k : ℕ) := (places k).sup (height k)
def last (k d : ℕ) := fee k+d-peak k

variable {k q d L n u : ℕ} {z : D}

theorem peak_attained (hk : 0<k) : ∃ z∈places k, peak k=height k z :=
  Finset.exists_mem_eq_sup _ (inhabited hk) _

theorem peak_le (cert : Safe k q) : peak k≤q :=
  Finset.sup_le_iff.mpr fun _ h => (at_root cert h).1

theorem wide (cert : Safe k q) (deep : Deep k q d) : q+1≤last k d := by
  have := peak_le cert
  unfold last
  unfold Deep at deep
  omega

theorem last_le (h : z∈places k) (d : ℕ) : last k d≤radiusBits k d z := by
  have bound : height k z≤peak k := Finset.le_sup h
  unfold last radiusBits
  omega

-- Even at short readings we can identify the *set* of labels.
-- The further question is whether some labels have merged.
theorem until_last (cert : Safe k q) (deep : Deep k q d) (lo : L≤last k d) (N : ℕ) :
    support k L d N=locations k L := by
  refine Finset.Subset.antisymm ?_ (read_back _ _)
  intro b h
  obtain ⟨n,_,a,rfl⟩ := support_iff.mp h
  obtain ⟨r,⟨hr,x⟩,_⟩ := (all_passes cert deep _).mp a
  have e := (at_address r n L).mp (coarsen (lo.trans (last_le hr d)) x)
  exact mem_image.mpr ⟨r,hr,e.symm⟩

theorem after_last (hk : 0<k) (cert : Safe k q) (deep : Deep k q d)
    (past : last k d<L) (N : ℕ) :
    (places k).card<(support k L d N).card := by
  rw [count cert deep ((wide cert deep).trans past.le),card_eq_sum_ones]
  apply sum_lt_sum (fun i _ => Nat.two_pow_pos _)
  obtain ⟨r,mem,eq⟩ := peak_attained hk
  refine ⟨r,mem,Nat.one_lt_pow ?_ (by decide)⟩
  unfold radiusBits
  unfold last at past
  omega

theorem separated (cert : Safe k q) :
    (locations k (q+1)).card=(places k).card := by
  apply card_image_of_injOn
  intro x hx y hy h
  exact distinct cert hx hy (ZMod.val_injective _ h)

theorem has_start (k : ℕ) : ∃ L, (locations k L).card=(places k).card :=
  ⟨Stripes.Phase.horizon k,Finset.card_image_iff.mpr (Stripes.Phase.separates k)⟩

def first (k : ℕ) := Nat.find (has_start k)

theorem first_le (cert : Safe k q) : first k≤q+1 :=
  Nat.find_min' (has_start k) (separated cert)

theorem distinct_iff (k L : ℕ) :
    (locations k L).card=(places k).card ↔ first k≤L := by
  constructor
  · exact fun eq => Nat.find_min' (has_start k) eq
  · intro lo
    have e : (locations k (first k)).card=(places k).card := Nat.find_spec (has_start k)
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have agree := coarsen lo (show view L x=view L y from ZMod.val_injective _ he)
    exact Finset.card_image_iff.mp e hx hy (congrArg ZMod.val agree)

theorem exact_window (hk : 0<k) (cert : Safe k q) (deep : Deep k q d) (L N : ℕ) :
    (support k L d N).card=(places k).card ↔ first k≤L ∧ L≤last k d := by
  rcases le_or_gt L (last k d) with lo|gt
  · rw [until_last cert deep lo,distinct_iff,and_iff_left lo]
  exact iff_of_false (after_last hk cert deep gt N).ne' (fun h => gt.not_ge h.2)

theorem rectangles {m q d : ℕ} (odd : m%2=1) (cert : Safe (2*m) q)
    (deep : Deep (2*m) q d) (L N : ℕ) :
    Faithful m L d N ↔ first (2*m)≤L ∧ L≤last (2*m) d := by
  have pos : 0<2*m := by omega
  rw [honest_iff odd,distinct_iff,exact_window pos cert deep]
  tauto

end Window.Derivative
