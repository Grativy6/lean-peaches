import TheLastMeter
import TheMovingShadow
import EveryThirdTick

/- Room A on Dust, 28 December 2026. A label fixed before the stride choice.
   The decoder learns the stride. The record may arrive in any order. -/
namespace SharedLift
open EveryThirdTick.StrideStory

def Portable (N K : Nat) (menu : Nat → Prop) :=
  ∃ label : Fin N → Fin K, ∃ read : Nat → List Nat → Fin K → Nat,
    ∀ s, menu s → ∀ i : Fin N, ∀ xs, xs.Perm (tape N s i.val) →
      read s xs (label i)=i.val

theorem lower {N K : Nat} {menu : Nat → Prop} (hN : 0<N)
    (works : Portable N K menu) (s : Nat) (use : menu s) :
    Nat.gcd s N≤K := by
  obtain ⟨label,read,ok⟩ := works
  let g := Nat.gcd s N
  have pos : 0<g := Nat.gcd_pos_of_pos_right _ hN
  have bound : g≤N := Nat.gcd_le_right _ hN
  have snap : ElevatorBits.CanDecode N g K := by
    refine ⟨label,fun q z => read s (tape N s (g*q)) z,fun i => ?_⟩
    have same : tape N s (g*ElevatorBits.reading g i)=tape N s i.val := by
      apply (one_orbit_iff hN s _ _).mpr
      exact Nat.mul_div_cancel_left _ pos
    exact ok s use i _ (same ▸ List.Perm.refl _)
  simpa only [Nat.min_eq_right bound] using (ElevatorBits.labels_iff pos).mp snap

def restore (N K s : Nat) (xs : List Nat) (z : Fin K) :=
  let first := Nat.gcd s N * unpack N s xs
  first+(z.val+K-first%K)%K

theorem wrap {x K j : Nat} (lt : j<K) :
    ((x+j)%K+K-x%K)%K=j := by
  have m := Nat.mod_lt x (show 0<K by omega)
  have shift : ((x+j)%K+K-x%K)%K=((x+j)+(K-x%K))%K := by
    rw [Nat.add_sub_assoc (by omega : x%K≤K),Nat.mod_add_mod]
  rw [shift,Nat.add_mod, Nat.add_mod x j K,Nat.mod_add_mod]
  have eq : x%K+j%K+(K-x%K)%K=j+K ∨ x%K+j%K+(K-x%K)%K=j := by
    rw [Nat.mod_eq_of_lt lt]
    by_cases h : x%K=0
    · right;rw [h,Nat.sub_zero,Nat.mod_self];omega
    · left;rw [Nat.mod_eq_of_lt (show K-x%K<K by omega)];omega
  rcases eq with e|e
  · rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt lt]
  · rw [e,Nat.mod_eq_of_lt lt]

theorem minimum (N K : Nat) (menu : Nat → Prop) (hN : 0<N) (live : ∃ s,menu s) :
    Portable N K menu ↔ ∀ s,menu s → Nat.gcd s N≤K := by
  refine ⟨fun h => lower hN h,fun cap => ?_⟩
  obtain ⟨s,hs⟩ := live
  have pos := Nat.lt_of_lt_of_le (Nat.gcd_pos_of_pos_right s hN) (cap s hs)
  refine ⟨fun i => ⟨i.val%K,Nat.mod_lt _ pos⟩,restore N K,?_⟩
  intro r hr i xs perm
  let g := Nat.gcd r N
  let x := g*(i.val/g)
  let j := i.val%g
  have p : 0<g := Nat.gcd_pos_of_pos_right _ hN
  have h : j<K := Nat.lt_of_lt_of_le (Nat.mod_lt _ p) (cap r hr)
  have split : x+j=i.val := Nat.div_add_mod i.val g
  unfold restore;rw [scrambled hN r i.val perm]
  change x+(i.val%K+K-x%K)%K=i.val
  have e := wrap (x:=x) h
  rw [split] at e
  rw [e,split]

-- With one label, known starting phase reduces to the original fixed schedule.
theorem unlabelled (N : Nat) (times : List Nat) :
    Function.Injective (TraceLower.record (TraceLower.meter (N:=N)) times) ↔
    ∀ r, 0<r → r<N → ∃ t∈times, t%N=r :=
  TraceLower.schedule_iff times
def pair (s : Nat) := s=3 ∨ s=4
theorem exampleCost (K : Nat) : Portable 12 K pair ↔ 4≤K := by
  rw [minimum 12 K pair (by decide) ⟨3,.inl rfl⟩]
  constructor
  · intro ok;exact ok 4 (.inr rfl)
  · intro k s use
    rcases use with rfl|rfl
    · exact Nat.le_trans (by decide : Nat.gcd 3 12≤4) k
    · exact k
end SharedLift
