import WindowBound
import ReadingPrice
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

open Window.Signs

def halfTest (i j : ℕ) := (List.range j).all fun w =>
  (stages 0 (i+w)).all fun s =>
    decide (stamp s (i+w) 33 → s=1 ∧ i+w=33)

theorem half_cover (h : halfTest i j=true) (lo : i≤r) (hi : r < i+j)
    (m : t∈stages 0 r) (f : stamp t r 33) : t=1 ∧ r=33 := by
  have u := List.all_eq_true.mp h (r-i) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at u
  exact of_decide_eq_true (List.all_eq_true.mp u _ m) f

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem test0 : halfTest 0 715=true := by decide +kernel
theorem test1 : halfTest 715 715=true := by decide +kernel
theorem test2 : halfTest 1430 715=true := by decide +kernel
theorem test3 : halfTest 2145 715=true := by decide +kernel
theorem test4 : halfTest 2860 715=true := by decide +kernel
theorem test5 : halfTest 3575 715=true := by decide +kernel
theorem test6 : halfTest 4290 715=true := by decide +kernel
theorem test7 : halfTest 5005 715=true := by decide +kernel
theorem test8 : halfTest 5720 715=true := by decide +kernel

theorem measured (hr : r<6435) (m : t∈stages 0 r) (f : stamp t r 33) :
    t=1 ∧ r=33 := by
  by_cases g0 : r < 715
  · exact half_cover test0 (by omega) g0 m f
  by_cases g1 : r < 1430
  · exact half_cover test1 (by omega) g1 m f
  by_cases g2 : r < 2145
  · exact half_cover test2 (by omega) g2 m f
  by_cases g3 : r < 2860
  · exact half_cover test3 (by omega) g3 m f
  by_cases g4 : r < 3575
  · exact half_cover test4 (by omega) g4 m f
  by_cases g5 : r < 4290
  · exact half_cover test5 (by omega) g5 m f
  by_cases g6 : r < 5005
  · exact half_cover test6 (by omega) g6 m f
  by_cases g7 : r < 5720
  · exact half_cover test7 (by omega) g7 m f
  exact half_cover test8 (by omega) hr m f

theorem return33 (hp : p.Prime) (large : Far 16 32 p) (lo : 16<n)
    (late : n≠33) (eq : ways n 16=2^(32*p^e)) :
    n%16=1 ∧ n%6435=33 ∧ n ≡ 33 [MOD p] ∧ 2^36∣n-33 ∧ ¬2^37∣n-33 := by
  obtain ⟨c,land,f,v,w⟩ := far_read hp large (by decide) lo late eq
  have old : Land 16 32 33 := (odd_half 16).1
  have same := Window.Cofactor.unique (by decide) land old
  subst c
  obtain ⟨a,b⟩ := measured (Nat.mod_lt n (by decide)) w f
  have hit := (power_iff ..).mpr (show 16<n ∧ ∃ b, ways n 16=2^b from ⟨lo,_,eq⟩)
  have past : 33<n := by have := lower_half _ _ hit;omega
  exact ⟨a,b,v,Window.Warning.Lift.same_halfway_branch 4 n past a hit⟩

theorem before_height (small : a<16775000)
    (exactRow : Land 16 a c) : (a≤16 ∧ c=a) ∨ (a=32 ∧ c=33) := by
  rcases le_or_gt c 16 with low|high
  · have e : c=a := Nat.pow_right_injective (by decide : 1<2)
      ((saturated c 16 low).symm.trans exactRow)
    exact Or.inl ⟨e ▸ low,e⟩
  have hit : Extra c 16 := (power_iff ..).mpr ⟨high,_,exactRow⟩
  have fact : c=33 := by
    by_contra no
    exact small.not_ge (long_enough hit no exactRow)
  subst c
  exact Or.inr ⟨Nat.pow_right_injective (by decide : 1<2)
    (exactRow.symm.trans (odd_half 16).1),rfl⟩

theorem long_gap (hp : p.Prime) (ha : 16<a) (short : a<16775000) (miss : a≠32)
    (hi : 16<p) (he : 0<e) (eq : ways n 16=2^(a*p^e)) : p∈exceptions 16 a := by
  by_contra good
  obtain ⟨c,_,land,_⟩ := descent hp hi (by omega) he eq good
  rcases before_height short land with h|h
  · exact ha.not_ge h.1
  exact miss h.1

theorem if_short (hp : p.Prime) (ha : 0<a) (le : a≤16) (large : Far 16 a p)
    (lo : 16<n) (late : n≠33) (eq : ways n 16=2^(a*p^e)) :
    n ≡ a [MOD 120*p] ∧ (a%2=1 ∨ a%8=0 → n%16=a%16) ∧ n ≡ a [MOD oddMod a] := by
  obtain ⟨c,land,f,v,w⟩ := far_read hp large ha lo late eq
  have same := Window.Cofactor.unique (by decide) land (show Land 16 a a from saturated _ _ le)
  subst c
  obtain ⟨u,fst,last,_⟩ := to_120 ha le ⟨w,f⟩
  exact ⟨combine hp large.1 _ v u (by decide +kernel),fst,last⟩

end Window.Cofactor
