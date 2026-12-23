import OddAddress
import Packing
import Continue

namespace Window.Missing
open scoped Classical
open Finset Window.K Window.Samples Window.Warning Window.Address

-- Support after any lower cutoff. We count all ordinary rows satisfying
-- the divisibility promise, including those that fail the final hit test.
noncomputable def support (k L d N : ℕ) : Finset ℕ := by
  classical
  exact (range (2^L)).filter fun a => ∃ n, N≤n ∧ 2^d ∣ ways n k ∧ n%2^L=a

noncomputable def words (m L d N : ℕ) :=
  (support (2*m) L d N).image (seen m (Scale.free m) L)

variable {k m L d N r p s v n : ℕ}

theorem support_iff :
    r ∈ support k L d N ↔ ∃ n, N≤n ∧ 2^d ∣ ways n k ∧ n%2^L=r := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨x,_,_,rfl⟩ := h
  exact mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem small (h : r∈support k L d N) : r<2^L :=
  mem_range.mp (mem_filter.mp h).1

theorem agree (odd : m%2=1) (L n r : ℕ) :
    seen m (Scale.free m) L n=seen m (Scale.free m) L r ↔ n%2^L=r%2^L := by
  simpa only [pow_zero,Nat.mod_one,zero_add,true_and] using (together (odd_all odd) L n r).symm

theorem words_iff (odd : m%2=1) :
    r∈words m L d N ↔ ∃ n, N≤n ∧ 2^d ∣ ways n (2*m) ∧ seen m (Scale.free m) L n=r := by
  constructor
  · intro h
    obtain ⟨a,l,e⟩ := mem_image.mp h
    obtain ⟨x,g,c,rfl⟩ := support_iff.mp l
    exact ⟨x,g,c,((agree odd L x _).mpr (Nat.mod_mod _ _).symm).trans e⟩
  · rintro ⟨x,g,c,rfl⟩
    exact mem_image.mpr ⟨_,support_iff.mpr ⟨x,g,c,rfl⟩,(agree odd L _ _).mpr (Nat.mod_mod _ _)⟩

theorem same_count (odd : m%2=1) (L d N : ℕ) :
    (words m L d N).card=(support (2*m) L d N).card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  have a := (agree odd L x y).mp eq
  rwa [Nat.mod_eq_of_lt (small hx),Nat.mod_eq_of_lt (small hy)] at a

theorem low_places {U : ℕ} (l : L≤U) (h : n%2^U=r%2^U) : n%2^L=r%2^L := by
  have div := Nat.pow_dvd_pow 2 l
  rw [←Nat.mod_mod_of_dvd n div,h,Nat.mod_mod_of_dvd _ div]

theorem arbitrarily_late (hi : k<2*2^p) (hit : 2^d ∣ ways n k) (L N : ℕ) :
    n%2^L ∈ support k L d N := by
  let j := p+d+L
  let x := n+2^j*N
  have move (t : ℕ) : ways (n+2^(p+d)*t) k%2^d=ways n k%2^d := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,Lift.period_upper p _ _ hi _ (Nat.zero_le _),ih]
  have late : N≤x := (Nat.le_mul_of_pos_left N (Nat.two_pow_pos j)).trans (by unfold x;omega)
  refine support_iff.mpr ⟨x,late,?_,low_places (by unfold j;omega : L≤j)
    (Nat.add_mul_mod_self_left n (2^j) N)⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  unfold x j
  rw [pow_add _ (p+d),mul_assoc,move,Nat.mod_eq_zero_of_dvd hit]

theorem arbitrary_start (k L d N : ℕ) : support k L d N=support k L d 0 := by
  ext a
  constructor
  · intro h
    obtain ⟨x,_,c,rfl⟩ := support_iff.mp h
    exact support_iff.mpr ⟨x,Nat.zero_le _,c,rfl⟩
  · intro h
    obtain ⟨x,_,c,rfl⟩ := support_iff.mp h
    exact arbitrarily_late (p:=k) ((Nat.lt_two_pow_self).trans_le (by omega)) c _ _

theorem projection {U : ℕ} (le : L≤U) (k d N : ℕ) :
    support k L d N=(support k U d N).image (fun n => n%2^L) := by
  ext r
  constructor
  · intro h
    obtain ⟨x,v,c,rfl⟩ := support_iff.mp h
    exact mem_image.mpr ⟨_,support_iff.mpr ⟨x,v,c,rfl⟩,
      Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow _ le)⟩
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨x,v,c,rfl⟩ := support_iff.mp hu
    exact support_iff.mpr ⟨x,v,c,(Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ le)).symm⟩

end Window.Missing
