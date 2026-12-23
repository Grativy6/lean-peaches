import LaneEntry

noncomputable section
namespace Stripes.Lanes
open Finset Deep Duo Run Stripes.Continue Density

variable {k s : ℕ}

set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

/-- At the fourth split the even position separates on a 15-bit
    word. The representatives below also determine the first three
    steps. -/
theorem small_even (rem : k%2^15=28750) : path k 4=.divided := by
  have first : pairAt 28750 10 7 1 1=(3,1) := by
    have g := Note.sound (z:=⟨16,26,2⟩) (b:=4174) (a:=138) (d:=9)
      (by decide +kernel) (by decide) (by decide : 28750%2^13=4174)
    have h := Note.sound (z:=⟨14,23,0⟩) (b:=4174) (a:=394) (d:=9)
      (by decide +kernel) (by decide) (by decide : 28750%2^13=4174)
    exact Prod.ext g h
  have second : pairAt 28750 10 7 2 1=(3,1) := by
    have g := Note.sound (z:=⟨19,31,2⟩) (b:=4174) (a:=138) (d:=10)
      (by decide +kernel) (by decide) (by decide : 28750%2^13=4174)
    have h := Note.sound (z:=⟨17,26,0⟩) (b:=4174) (a:=650) (d:=10)
      (by decide +kernel) (by decide) (by decide : 28750%2^13=4174)
    exact Prod.ext g h
  have thirdStep : pairAt 28750 10 7 3 1=(1,3) := by
    have g := Note.sound (z:=⟨20,32,0⟩) (b:=4174) (a:=138) (d:=11)
      (by decide +kernel) (by decide) (by decide : 28750%2^13=4174)
    have h := third (k:=28750) (a:=1162) (d:=11) (c:=22) (h:=36)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    exact Prod.ext g h
  have last : pairAt 28750 10 7 4 9=(2,2) := by
    have g := read_one (k:=28750) (c:=24) (h:=38) (a:=1162) (d:=12) (m:=1)
      (by decide) (by decide) (by decide) (linear_layer (by decide +kernel)) (by decide +kernel)
    have h := read_one (k:=28750) (c:=24) (h:=38) (a:=3210) (d:=12) (m:=1)
      (by decide) (by decide) (by decide) (linear_layer (by decide +kernel)) (by decide +kernel)
    exact Prod.ext g h
  have agree := Duo.period (k:=28750) (l:=k) (Or.inr (by decide)) (by decide : 4 ≤ 38)
    (by rw [show 7+2*4=15 by rfl,rem];decide)
  rw [agree,path]
  norm_num [watch,first,second,thirdStep,last]

theorem both_short (rem : s%32768=28719) :
    path (s+12) 2=.divided ∧ path (s+31) 4=.divided := by
  have side := (two_steps (s/128)).1
  rw [oddAt,show 128*(s/128)+59=s+12 by omega,show s/128%16=0 by omega] at side
  exact ⟨side,small_even (by omega)⟩

theorem survives (rem : s%32768=28719) : Duo.both s 38 ∧ s%2^83 ∈ retained := by
  obtain ⟨oddPath,evenPath⟩ := both_short rem
  have result : Duo.both s 38 :=
    ⟨by omega,stays_done evenPath (by decide) (by decide),
      stays_done oddPath (by decide) (by decide)⟩
  refine ⟨result,mem_sdiff.mpr ⟨clear_subset 38 ((clear_iff (by decide) (by decide)).mpr result),?_⟩⟩
  rw [late_shape]
  unfold Reentry.evenX
  omega

end Stripes.Lanes
