import BorrowFormula

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

open Window.K (ways)

def wall : ℕ := 93536104789177786765035829293842113256880171123338
def longEven : ℕ := 191593648514330029150198821648168795386265809908372046
def longOdd : ℕ := 191623772806931363226152970968702342631675850808651835
def lowEven : ℕ := 31705906093921855405443254380147433923419635421774
def lowOdd : ℕ := 61830198695255931359592574913694679333460535701563

theorem address166 : Prefix wall 650 166 :=
  ⟨by decide,by decide,by decide⟩

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

/-- This one computation involves only indices 0 through 340.
    The 177-bit word is still smaller than the address. -/
theorem first_ticket : Ticket wall longEven 178 := by
  apply Ticket.from_check (m:=340) (u:=342) _ (by decide) (by decide)
  unfold ticket
  decide +kernel

theorem even_stops (c : Choice wall (start 650 0) (rate 650 0) x C D W) :
    Stops wall x 178 ∧ x%2^178=longEven := by
  have rem := c.same
  norm_num [start] at rem
  exact first_ticket.gives c (by unfold longEven;omega)

theorem other_end (pair : Paired wall W x y) (bound : 178 ≤ W)
    (eq : x%2^178=longEven) : y%2^178=longOdd := by
  have alt : Paired wall 178 longEven longOdd := by unfold Paired Nat.ModEq;decide
  have step : Paired wall 178 longEven y :=
    (Nat.ModEq.add_right y (show longEven ≡ x [MOD 2^178] from
      (Nat.mod_eq_of_lt first_ticket.low).trans eq.symm)).trans (pair.reduce bound)
  exact (step.partner alt).trans (by decide)

/-- The paired entry words really do need twelve extra digits.
    Their short costs and both ordinary sums follow symbolically. -/
theorem counterexample :
    ∃ C D W D' W' x y,
      Lifted.Row wall (start 650 0) (rate 650 0) x C D W ∧
      Lifted.Row wall (start 650 1) (rate 650 1) y C D' W' ∧
      Stops wall x 178 ∧ Stops wall y 178 ∧
      x%2^178=longEven ∧ y%2^178=longOdd ∧ C=wall+142 ∧
      D=46768052394588893382517914646921056628440085561740 ∧ D'=D+1 := by
  obtain ⟨C,D,W,D',W',x,y,l,r,_,_,pair⟩ := address166.rows
  obtain ⟨left,xval⟩ := even_stops l.toChoice
  obtain ⟨F,small,right⟩ := reaches r.toChoice
  have eq := pair_time address166 r.toChoice pair left right
  subst F
  have yval := other_end pair (by omega) xval
  have charge := (early_order address166 l.toChoice left).2.1
  have cost : C=wall+142 := by rwa [show wall+fixedBorrows 650+(178-onset 650)=wall+142 by decide] at charge
  have d := l.depth
  have d' := r.depth
  rw [cost] at d d'
  refine ⟨_,_,_,_,_,_,_,l,r,left,right,xval,yval,cost,?_,?_⟩
  · exact d
  rw [d,d']
  decide

theorem exact_zeros :
    lowEven+lowOdd=wall-1 ∧
    (ways wall lowEven).factorization 2=210 ∧
    (ways wall lowOdd).factorization 2=210 := by
  obtain ⟨C,D,W,D',W',x,y,l,r,s,t,xeq,yeq,_⟩ := counterexample
  have first := (early_order address166 l.toChoice s).2.2 (by decide)
  have last := (early_order address166 r.toChoice t).2.2 (by decide)
  have eqx : x%2^166=lowEven := by
    rw [← Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (by decide : 166 ≤ 178)),xeq]
    decide
  have eqy : y%2^166=lowOdd := by
    rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow 2 (by decide : 166 ≤ 178)),yeq]
    decide
  rw [eqx] at first
  rw [eqy] at last
  exact ⟨by decide,first,last⟩

end Stripes.BorrowTime
