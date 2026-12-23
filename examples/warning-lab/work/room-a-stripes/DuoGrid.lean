import DuoTotals

noncomputable section
namespace Stripes.Duo
open Deep Finset
open scoped Classical

variable {t j s k : ℕ}

def width (t : ℕ) := 7+2*t
def start (j : ℕ) := 128*j+47
def pool (t : ℕ) := (joint t).image start
def clear (t : ℕ) := (settled t).image start
def pass (s t : ℕ) := s%128=47 ∧ path (s+31) t≠.lost ∧ path (s+12) t≠.lost
def both (s t : ℕ) := s%128=47 ∧ path (s+31) t=.divided ∧ path (s+12) t=.divided

theorem start_inj : Function.Injective start := by
  intro a b eq
  unfold start at eq
  omega

theorem pool_card (t : ℕ) : (pool t).card=(joint t).card :=
  card_image_of_injective _ start_inj

theorem clear_card (t : ℕ) : (clear t).card=(settled t).card :=
  card_image_of_injective _ start_inj

theorem span (t : ℕ) : 2^width t=128*4^t := by
  rw [width,pow_add,pow_mul];rfl

theorem pool_small (mem : k ∈ pool t) : k<2^width t := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
  have := (joint_iff.mp hi).1
  rw [span,start];omega

theorem clear_subset (t : ℕ) : clear t ⊆ pool t :=
  image_mono _ (filter_subset _ _)

theorem mark (j : ℕ) (S : Finset ℕ) : start j ∈ S.image start ↔ j ∈ S := by
  refine ⟨fun h => ?_,mem_image_of_mem _⟩
  obtain ⟨k,mem,eq⟩ := mem_image.mp h
  exact start_inj eq ▸ mem

theorem direct (small : j<4^t) :
    (start j ∈ pool t ↔ pass (start j) t) ∧
    (start j ∈ clear t ↔ evenAt t j=.divided ∧ oddAt t j≠.lost) := by
  have a : start j ∈ pool t ↔ j ∈ joint t := mark _ _
  have b : start j ∈ clear t ↔ j ∈ settled t := mark _ _
  rw [a,b,joint_iff,settled_iff,pass,evenAt,oddAt,start,add_assoc,add_assoc]
  simp [small]

theorem same_remainder (cap : t≤38) :
    (s%2^width t%128=s%128) ∧
    (s%128=47 →
      path (s%2^width t+31) t=path (s+31) t ∧
      path (s%2^width t+12) t=path (s+12) t) := by
  have rem : s%2^width t%128=s%128 :=
    Nat.mod_mod_of_dvd _ (show 2^7 ∣ 2^width t from pow_dvd_pow _ (by unfold width;omega))
  refine ⟨rem,?_⟩
  intro low
  have same : s%2^width t ≡ s [MOD 2^width t] := by rw [Nat.ModEq,Nat.mod_mod]
  exact ⟨period (Or.inr (by omega)) cap (same.add_right _),
    period (Or.inl (by omega)) cap (same.add_right _)⟩

theorem pool_iff (cap : t ≤ 38) : s%2^width t ∈ pool t ↔ pass s t := by
  obtain ⟨rem,eq⟩ := same_remainder (s:=s) cap
  by_cases low : s%128=47
  · let j := s%2^width t/128
    have small : j<4^t :=
      Nat.div_lt_of_lt_mul (by rw [← span];exact Nat.mod_lt s (Nat.two_pow_pos _))
    have link : start j=s%2^width t := by unfold j start;omega
    have key := (direct small).1
    rw [link,pass,rem,(eq low).1,(eq low).2] at key
    exact key
  rw [pass]
  simp only [low,false_and,iff_false]
  intro mem
  obtain ⟨j,_,same⟩ := mem_image.mp mem
  unfold start at same;omega

theorem clear_iff (old : 2 ≤ t) (cap : t ≤ 38) :
    s%2^width t ∈ clear t ↔ both s t := by
  obtain ⟨rem,eq⟩ := same_remainder (s:=s) cap
  have key (j : ℕ) : oddAt t j≠.lost ↔ oddAt t j=.divided := by
    rw [odd_fixed old,oddLabel];split <;> decide
  by_cases low : s%128=47
  · let j := s%2^width t/128
    have small : j<4^t :=
      Nat.div_lt_of_lt_mul (by rw [← span];exact Nat.mod_lt s (Nat.two_pow_pos _))
    have link : start j=s%2^width t := by unfold j start;omega
    have done := (direct small).2
    rw [key j,show evenAt t j=path (start j+31) t by
      rw [evenAt,start,add_assoc],show oddAt t j=path (start j+12) t by
      rw [oddAt,start,add_assoc],link,(eq low).1,(eq low).2] at done
    simpa only [both,low,true_and] using done
  have fromPool : s%2^width t ∉ pool t := by rw [pool_iff cap,pass];simp [low]
  exact iff_of_false (fun h => fromPool (clear_subset _ h)) (fun h => low h.1)

end Stripes.Duo
