import ShareRuns
import UnbrokenPair

noncomputable section
namespace Stripes.Share
open Density Frequency Finset Run Seeds Deep Reflection Window.Settling
open Window.Roots (places)
open scoped Classical

variable {A a n b x y k l z e m q i j r u v t d p D X N : ℕ}

open Stripes.Continue

theorem at18 : Good (fast 12 35 2036) ∧ Good (slow 12 35 2077) :=
  two (eighteen.mpr (by decide)) (eighteen.mpr (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (at_eighteen (by decide) (by decide))

set_option maxHeartbeats 450000
set_option maxRecDepth 20000

theorem transfer26 : Transfer 40114 26 5 3 16 := by
  have g : Shape 26 5 3 := ⟨by decide,by decide,by decide⟩
  exact continued g (by decide) (third (c:=31) (h:=56)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

theorem control26 :
    indexAt 367794 26 16 2 1=3 ∧ indexAt 367794 26 16 3 1=2 := by
  simp only [indexAt,addr,mul_one,show 26+2^16=65562 by decide,
    show 16+2=18 by decide,show 16+3=19 by decide]
  refine ⟨third (a:=65562) (d:=18) (c:=34) (h:=62)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),?_⟩
  apply read_one (a:=65562) (d:=19) (c:=36) (h:=64) (m:=1)
    (by decide) (by decide) (by decide)
  · exact linear_layer (by decide +kernel)
  · decide +kernel

theorem at26 : Good (fast 16 33 40114) ∧ Good (slow 16 33 25447) := by
  have h : Paired 26 16 40114 25447 := by unfold Paired Nat.ModEq;decide
  have tr := transfer26.move (by decide : 40114%2^16=367794%2^16)
  have price : TwoSides 40114 25447 26 16 33 :=
    Deep.observed tr (by unfold Paired Nat.ModEq;decide) control26.1 control26.2
      (by decide) (by decide) (by decide)
  exact two transfer26 (transfer26.reflect h) (by decide) (by decide)
    (by decide) (by decide) (by decide) price

theorem transfer98 : Transfer 9932909650262665 98 7 5 54 := by
  have g : Shape 98 7 5 := ⟨by decide,by decide,by decide⟩
  exact continued g (by decide) (third (c:=105) (h:=203)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))

theorem control98 :
    indexAt 100004902197672585 98 54 2 1=3 ∧ indexAt 100004902197672585 98 54 3 1=2 := by
  simp only [indexAt,addr,mul_one,show 54+2=56 by decide,show 54+3=57 by decide]
  refine ⟨third (a:=98+2^54) (d:=56) (c:=108) (h:=209)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel),?_⟩
  apply read_one (a:=98+2^54) (d:=57) (c:=110) (h:=212) (m:=1)
    (by decide) (by decide) (by decide)
  · exact linear_layer (by decide +kernel)
  · decide +kernel

theorem at98 :
    Good (fast 54 14 9932909650262665) ∧ Good (slow 54 14 8081488859219416) := by
  have h : Paired 98 54 9932909650262665 8081488859219416 := by unfold Paired Nat.ModEq;decide
  have tr := transfer98.move
    (by decide : 9932909650262665%2^54=100004902197672585%2^54)
  have price : TwoSides 9932909650262665 8081488859219416 98 54 14 :=
    Deep.observed tr (by unfold Paired Nat.ModEq;decide) control98.1 control98.2
      (by decide) (by decide) (by decide)
  exact two transfer98 (transfer98.reflect h) (by decide) (by decide)
    (by decide) (by decide) (by decide) price

theorem singles (tr : Transfer x a n p d) (pair : Paired a d x y)
    (low : x < 2^d) (hi : y < 2^d) (small : d+2 ≤ 83) :
    Good (branch x d 1 2) ∧ Good (branch y d 1 2) :=
  ⟨single tr low small,single (tr.reflect pair) hi small⟩

theorem at50 : Good (branch 191347068 28 1 2) ∧ Good (branch 77088437 28 1 2) := by
  have g : Shape 50 6 4 := ⟨by decide,by decide,by decide⟩
  have t : Transfer 191347068 50 6 4 28 := continued g (by decide) (third (c:=54) (h:=103)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  exact singles t (by unfold Paired Nat.ModEq;decide) (by decide) (by decide) (by decide)

theorem at58 : Good (branch 234959514 32 1 2) ∧ Good (branch 4060007839 32 1 2) :=
  singles (control58 (Or.inl rfl)).1 (by unfold Paired Nat.ModEq;decide)
    (by decide) (by decide) (by decide)

theorem at66 : Good (branch 180313079568 39 1 2) ∧ Good (branch 369442734385 39 1 2) := by
  have g : Shape 66 7 6 := ⟨by decide,by decide,by decide⟩
  have t : Transfer 180313079568 66 7 6 39 := continued g (by decide) (third (c:=74) (h:=144)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  exact singles t (by unfold Paired Nat.ModEq;decide) (by decide) (by decide) (by decide)

theorem at114 :
    Good (branch 289996392523440908 62 1 2) ∧ Good (branch 4321689625903947109 62 1 2) := by
  have g : Shape 114 7 4 := ⟨by decide,by decide,by decide⟩
  have t : Transfer 289996392523440908 114 7 4 62 := continued g (by decide)
    (third (c:=122) (h:=238)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  exact singles t (by unfold Paired Nat.ModEq;decide) (by decide) (by decide) (by decide)

def lanes : List Entry := [
  fast 12 35 2036, slow 12 35 2077,
  fast 16 33 40114, slow 16 33 25447,
  fast 54 14 9932909650262665, slow 54 14 8081488859219416,
  branch 191347068 28 1 2, branch 77088437 28 1 2,
  branch 234959514 32 1 2, branch 4060007839 32 1 2,
  branch 180313079568 39 1 2, branch 369442734385 39 1 2,
  branch 289996392523440908 62 1 2, branch 4321689625903947109 62 1 2]

theorem all_lanes : ∀ z ∈ lanes, Good z := by
  simp only [lanes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨at18.1,at18.2,at26.1,at26.2,at98.1,at98.2,at50.1,at50.2,
    at58.1,at58.2,at66.1,at66.2,at114⟩

end Stripes.Share
