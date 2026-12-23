import CertifiedShare

noncomputable section
namespace Stripes.Share
open Density Frequency Finset Run Seeds Deep Reflection Window.Settling
open Window.Roots (places)
open scoped Classical

variable {A a n b x y k l z e m q i j r u v t d p D X N : ℕ}

open Lifted Filter Topology

theorem gain_for (z : Lifted.Row (addressAt i) (firstWord i) (orderAt i) x N d e) :
    gain i=(if 2*(d:ℤ)+orderAt i=N then (3:ℝ) else 4)/2^(e+2) := by
  obtain ⟨cost,depth,width,_⟩ := (dataAt i).row.toChoice.unique z.toChoice
  simp only [gain,rest,price,cost,depth,width]
  split <;> simp

set_option exponentiation.threshold 400 in
theorem first_terms :
    through 1=5/(2:ℝ)^200+7/2^331 := by
  obtain ⟨x,y,a,b,_⟩ := at394
  obtain ⟨z,w,c,d,_⟩ := at650
  have first := gain_for (i:=2) (x:=x) (N:=394) (d:=197) (e:=199) a
  have second := gain_for (i:=3) (x:=y) (N:=394) (d:=198) (e:=198) b
  have third := gain_for (i:=4) (x:=z) (N:=655) (d:=328) (e:=329) c
  have fourth := gain_for (i:=5) (x:=w) (N:=655) (d:=328) (e:=329) d
  have shape : window 1=insert 2 (insert 3 (insert 4 ({5} : Finset ℕ))) := by decide +kernel
  rw [through,shape,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_singleton,first,second,third,fourth]
  norm_num [orderAt,baseAt,parityAt,Lifted.rate]

def floorValue : ℝ := fraction+(5/(2:ℝ)^200+7/2^331)

set_option maxRecDepth 5000 in
theorem interval :
    floorValue < result ∧ result ≤ floorValue+1/2^(2^38:ℕ) := by
  have bounds := enclosure (by decide : 1 ≤ 1)
  rw [first_terms,tail,show 37+1=38 by decide] at bounds
  exact ⟨add_lt_add_right bounds.1 fraction, by
    rw [result,floorValue,add_assoc]
    exact add_le_add_right bounds.2 fraction⟩

set_option maxRecDepth 5000 in
/-- A lower bound from a single sufficient event with its own
    ordinary density. The true count is strictly larger eventually. -/
theorem certificate :
    (∃ S : Finset ℕ, Grid S ∧
      (∀ X, combined S X ⊆ losingBelow X) ∧
      Tendsto (fun X : ℕ => ((combined S X).card:ℝ)/X) atTop (𝓝 result)) ∧
    Irrational result ∧
    floorValue < result ∧ result ≤ floorValue+1/2^(2^38:ℕ) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, result+δ < ((losingBelow X).card:ℝ)/X := by
  obtain ⟨S,g⟩ := grid
  exact ⟨⟨S,g,guaranteed g,g.limit⟩,not_rational,interval.1,interval.2,lower_margin⟩

end Stripes.Share
