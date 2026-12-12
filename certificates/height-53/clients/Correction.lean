import clients.TwoLists
import clients.Enhanced

/-! Convert the signed integer inputs to two bounded observations.
The second list alone has mass zero, so the adjusted row still reads one. -/
namespace CleanPeaches.SecondRow.Lists
open SignedAbel ListRow ResidueRow

def correction (x : Lists) := AbelCounter.primitive (amount x.pos) (amount x.neg) x.base.den

theorem adjusted {x : Lists} (ok : x.ready) {r : ResidueRow} (h : Prefix r x.base.running) :
    ∃ s : ResidueRow, Prefix s (fun n ↦ x.base.running n + x.correction n) := by
  obtain ⟨base,p,q,bal,_,_⟩ := ok
  obtain ⟨pos,hp⟩ := represents p
  obtain ⟨neg,hq⟩ := represents q
  refine ⟨r.addScaled (pos.addScaled neg (-1)) (1/(x.base.den:ℚ)),?_,fun k ↦ ?_⟩
  · dsimp only
    rw [h.1,correction,AbelCounter.primitive,initial p,initial q,bal,sub_self,zero_div,add_zero]
  rw [value_addScaled,value_addScaled]
  have a := hp k
  rw [bal] at a
  unfold correction AbelCounter.primitive
  linear_combination h.2 k + (1/(x.base.den:ℚ)) * a - (1/(x.base.den:ℚ)) * hq k

theorem correction_limit {x : Lists} (ok : x.ready) (k : ℕ) :
    |(x.correction k:ℝ)| ≤ (x.capQ:ℝ)/x.base.den := by
  obtain ⟨_,_,_,_,hi,lo⟩ := ok
  rw [correction,AbelCounter.primitive_abs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold FiniteRadius.gap
  have p := bounded x.pos k
  have q := bounded x.neg k
  omega

theorem witness {x : Lists} (ok : x.ready) :
    ∃ z : Pair, z.P = x.base.running ∧ z.Q = x.correction ∧
      z.B = (x.base.ceiling:ℝ)/x.base.den ∧ z.C = (x.capQ:ℝ)/x.base.den := by
  obtain ⟨r,hr⟩ := Data.row ok.1
  obtain ⟨s,hs⟩ := adjusted ok hr
  exact ⟨⟨_,_,_,_,r,s,hr,hs,Data.bound ok.1,correction_limit ok⟩,rfl,rfl,rfl,rfl⟩

end CleanPeaches.SecondRow.Lists
