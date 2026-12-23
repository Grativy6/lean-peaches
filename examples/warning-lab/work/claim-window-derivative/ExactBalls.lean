import DerivativeGate
noncomputable section
namespace Window.Derivative
open scoped Classical
open Finset Window.K Window.Roots Window.Settling Window.Missing

def radiusBits (k d : ℕ) (z : D) := fee k+d-height k z
def labels (k L d : ℕ) (z : D) := copies z L (radiusBits k d z)

variable {k q d n L N : ℕ} {z : D}

theorem room (cert : Safe k q) (deep : Deep k q d) (h : z∈places k) :
    q+1≤radiusBits k d z := by
  have := (at_root cert h).1
  unfold radiusBits
  unfold Deep at deep
  omega

theorem pass_at (cert : Safe k q) (deep : Deep k q d) (h : z∈places k)
    (near : view (q+1) (n:D)=view (q+1) z) :
    2^d ∣ ways n k ↔ view (radiusBits k d z) (n:D)=view (radiusBits k d z) z := by
  rw [pass_iff]
  obtain ⟨small,v⟩ := at_root cert h
  exact trade (root_value h) v (Nat.lt_succ_of_le small) near
    (by unfold Deep at deep;omega)

theorem all_passes (cert : Safe k q) (deep : Deep k q d) (n : ℕ) :
    2^d ∣ ways n k ↔ ∃! z : D, z∈places k ∧
      view (radiusBits k d z) (n:D)=view (radiusBits k d z) z := by
  constructor
  · intro p
    obtain ⟨x,h,near⟩ := finds cert deep p
    refine ⟨x,⟨h,(pass_at cert deep h near).mp p⟩,?_⟩
    rintro y ⟨hy,e⟩
    exact distinct cert hy h ((coarsen (room cert deep hy) e).symm.trans near)
  · rintro ⟨x,⟨h,e⟩,_⟩
    exact (pass_at cert deep h (coarsen (room cert deep h) e)).mpr e

theorem union_eq (cert : Safe k q) (deep : Deep k q d) (L N : ℕ) :
    support k L d N=(places k).biUnion (labels k L d) := by
  ext b
  constructor
  · intro mem
    obtain ⟨x,_,ok,rfl⟩ := support_iff.mp mem
    obtain ⟨r,⟨h,e⟩,_⟩ := (all_passes cert deep _).mp ok
    exact mem_biUnion.mpr ⟨r,h,address_of e L⟩
  · intro mem
    obtain ⟨r,h,t⟩ := mem_biUnion.mp mem
    obtain ⟨x,eq,e⟩ := continue_at t
    have pass := (pass_at cert deep h (coarsen (room cert deep h) e)).mpr e
    rw [←eq]
    exact arbitrarily_late (p:=k) ((Nat.lt_two_pow_self).trans_le (by omega)) pass L N

theorem on_branch (h : z∈places k) (c : Safe k q) (u : Deep k q d)
    (large : q+1≤L) {x : ℕ} (mem : x∈labels k L d z) :
    view (q+1) (x:D)=view (q+1) z :=
  coarsen (le_min large (room c u h)) (membership.mp mem).2

theorem apart (cert : Safe k q) (deep : Deep k q d) (large : q+1≤L) :
    (↑(places k) : Set D).PairwiseDisjoint (labels k L d) := by
  intro x hx y hy ne
  apply disjoint_left.mpr
  intro b bx by'
  exact ne (distinct cert hx hy ((on_branch hx cert deep large bx).symm.trans
    (on_branch hy cert deep large by')))

theorem count (cert : Safe k q) (deep : Deep k q d) (large : q+1≤L) (N : ℕ) :
    (support k L d N).card=∑ z∈places k, 2^(L-radiusBits k d z) := by
  rw [union_eq cert deep,card_biUnion (apart cert deep large)]
  exact sum_congr rfl fun _ _ => number _ _ _

end Window.Derivative
