import PendingCap
import GridLower

noncomputable section
namespace Fragments
open Finset Stripes Stripes.Deep Stripes.Share Stripes.Continue
open Stripes.Reflection
open scoped Classical

variable {x y a n p d e f b t r s u : ℕ} {S T : Finset ℕ}

def Priced (z : Entry) (r : ℕ) :=
  ∃ S, Covers z.b z.e 83 S ∧ S.card=z.weight ∧ Price S r

theorem short_extension (x : ℕ) (le : e≤83) : Short (extensions 83 e x) e := by
  intro i j H
  simp only [seen,P,extensions,mem_filter,mem_range,Nat.mod_lt _ (Nat.two_pow_pos 83),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le),H]

theorem light (z : Entry) (G : Good z) (L : z.b<2^z.e)
    (F : z.weight=2^(83-z.e)) : Priced z 1 := by
  obtain ⟨S,C,E⟩ := G
  have h : S=extensions 83 z.e z.b := by
    apply eq_of_subset_of_card_le _ ((extension_count L C.fits).trans_le (E.trans F).symm.le)
    intro i I
    exact mem_filter.mpr ⟨mem_range.mpr (C.small i I),
      (C.sound i (by rwa [Nat.mod_eq_of_lt (C.small i I)])).1⟩
  refine ⟨S,C,E,by_scale (e:=z.e) ?_ C.small C.fits (by rw [E,F,mul_one])⟩
  rw [h]
  exact short_extension _ C.fits

theorem minus (U : Short S e) (V : Short T f) (L : e≤f) : Short (S \ T) f := by
  intro i j h
  simp only [seen,mem_sdiff]
  exact and_congr (U.more L i j h) (not_congr (V i j h))

theorem instant (tr : Transfer x a n p d) (low : x<2^d) (le : d≤83) :
    Price (Share.immediate d x) 3 := by
  have c := three_valid tr low le
  apply by_scale _ c.small le
  · rw [three low (by have := tr.terms.1;omega) le,Nat.mul_comm]
  · exact minus (short_extension _ (by omega)) (short_extension _ le) (Nat.sub_le _ _)

theorem fuse (tr : Transfer x a n p d) (low : x<2^d)
    (U : Covers x d 83 T) (B : Price T u) :
    Price (Share.immediate d x ∪ T) (3+u) := by
  apply (instant tr low U.fits).join B
  apply disjoint_left.mpr
  intro i H M
  have L := U.small i M
  exact (mem_sdiff.mp H).2 (mem_filter.mpr ⟨mem_range.mpr L,
    (U.sound i (by rwa [Nat.mod_eq_of_lt L])).1⟩)

theorem priced_branch (tr : Transfer x a n p d) (low : x<2^d)
    (wide : d+2*t≤83) (cap : baseOrder d p+3*(1+t)<2^d)
    (qty : count x a d 1 1 t .lost=b) (cost : Price (lost x a d t) u) :
    Priced (Share.branch x d t b) (3+u) := by
  obtain ⟨C,E⟩ := depth_size tr low wide cap
  have imp := three_valid tr low C.fits
  have weaker : Covers (x%2^(d-2)) (d-2) 83 (lost x a d t) := by
    refine ⟨by omega,C.small,fun k H => ?_⟩
    obtain ⟨m,h⟩ := C.sound k H
    exact ⟨by rw [←Nat.mod_mod_of_dvd k (Nat.pow_dvd_pow 2 (Nat.sub_le d 2)),m],h⟩
  have dis : Disjoint (Share.immediate d x) (lost x a d t) := by
    apply disjoint_left.mpr
    intro i L I
    have lt := C.small i I
    exact (mem_sdiff.mp L).2 (mem_filter.mpr ⟨mem_range.mpr lt,
      (C.sound i (by rwa [Nat.mod_eq_of_lt lt])).1⟩)
  refine ⟨_,imp.join weaker,?_,fuse tr low C cost⟩
  rw [card_union_of_disjoint dis,three low (by have := tr.terms.1;omega) C.fits,E,qty]
  rfl

theorem two_charges (first : Transfer x a n p d) (second : Transfer y a n p d)
    (lo : x<2^d) (hi : y<2^d) (wide : d+2*t≤83)
    (cap : baseOrder d p+3*(1+t)<2^d) (pos : 2≤t)
    (pair : ∀ i, 2 ≤ i → i ≤ t → TwoSides x y a d i) :
    Priced (fast d t x) 9 ∧ Priced (slow d t y) (3+(Due t+2)/3) := by
  obtain ⟨_,left,_,right⟩ := pair t pos le_rfl
  have X : count x a d 1 1 t .lost=3*4^(t-1) := by
    rw [show (4:ℕ)^t=4^(t-1)*4 by rw [←pow_succ,Nat.sub_add_cancel (by omega)]] at left
    omega
  have Y : count y a d 1 1 t .lost=(11*4^t-32)/12 := by omega
  constructor
  · have cost := trails first lo wide cap pos (q:=0)
      (fun i l h => by have := (pair i l h).2.1;omega) (Or.inl rfl)
    simpa [Fee,fast] using priced_branch first lo wide cap X cost
  · have cost := discounted second hi wide cap pos
      (fun i l h => (pair i l h).2.2)
    exact priced_branch second hi wide cap Y (charge cost)

theorem one_charge (tr : Transfer x a n p d) (low : x<2^d) (limit : d+2≤83) :
    Priced (Share.branch x d 1 2) 5 := by
  have old := tr.terms.1
  have cap : baseOrder d p+3*(1+1)<2^d := by
    have grows (j : ℕ) (past : 7≤j) : 2*j+6<2^j := by
      induction j,past using Nat.le_induction with
      | base => decide
      | succ i _ ih => rw [pow_succ];omega
    have h := grows d old
    unfold baseOrder
    omega
  have data := depth_size tr low (t:=1) limit cap
  exact priced_branch tr low limit cap (first_round tr)
    (by_scale (sliced x a d 1 limit) data.1.small limit
      (by rw [data.2,first_round tr]))

end Fragments
