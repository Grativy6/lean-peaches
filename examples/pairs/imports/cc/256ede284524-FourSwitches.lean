import EveryWindow

namespace Orchard
open Window.Rung Window.Census Window.Roots Stripes.Slide
noncomputable def experiment (u : Nat) := deficit (16+u)
def actual (t : Nat) := experiment (2*t)=experiment 0

def estimate (k : Nat) : Option Nat :=
  if (forest k 32 0).isSome then some (k-(seeds k 32).length) else none

theorem true_count {k j : Nat} (p : 0<k) (ok : estimate k=some j) : deficit k=j := by
  unfold estimate at ok
  split at ok
  · next yes =>
    obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp yes
    rw [deficit,←exact_count p e]
    exact Option.some.inj ok
  · contradiction

set_option maxHeartbeats 10000000
set_option maxRecDepth 32768

theorem counts (t : Nat) (lo : t<16) :
    estimate (16+2*t)=some (if t=15 then 2 else 0) := by
  have table : ∀ i : Fin 16,
      estimate (16+2*i.val)=some (if i.val=15 then 2 else 0) := by decide +kernel
  exact table ⟨t,lo⟩

theorem count (t : Nat) (lo : t<16) : experiment (2*t)=(if t=15 then 2 else 0) :=
  true_count (by omega) (counts _ lo)

theorem four (t : Nat) (lo : t<16) : actual t ↔ t≠15 := by
  have base : experiment 0=0 := count 0 (by decide)
  unfold actual
  rw [count t lo,base]
  split <;> omega

end Orchard
