import ThreePhases

namespace Window.FixedPair
open Window.PrimeBand Window.Address Window.Warning

set_option maxRecDepth 12000
set_option exponentiation.threshold 4000
set_option Elab.async false

theorem compare91 :
    left 91 % 17=9 ∧ rightWord 91 %17=9 ∧
    17∣shared (left 91) (rightWord 91) ∧ aloud 17 91 1=[] := by
  decide +kernel

theorem wrong_address : forExponent 91=0 ∧ ¬∃ n, Late n 16 91 := by
  have empty := compare91.2.2.2
  have ne : count 17 91 1≠2 := by
    simp [count,options,empty]
  have := mt (exact_two (by decide : 0<1)).mpr ne
  exact ⟨by omega,Window.PrimeBand.stops (by decide) empty⟩

theorem at_seventeen : forExponent 17=1 := by
  have a : count 17 17 1=2 := by
    rw [count,options,seventeen_word.1]
    decide
  have b : count 17 17 2≠2 := by
    rw [count,options,seventeen_word.2.1]
    decide
  have := (exact_two (by decide : 0<1)).mp a
  have := mt (exact_two (by decide : 0<2)).mpr b
  omega

theorem at_seventy_two :
    count 17 72761 1=2 ∧ count 17 72761 2=2 ∧
    count 17 72761 3=1 ∧ count 17 72761 4=0 := by
  simp only [count,options,depth_control.1,depth_control.2.1,depth_control.2.2.1,end_control]
  decide

theorem twice : forExponent 72761=2 ∧ bill 72761≠0 := by
  have h := at_seventy_two
  have := (exact_two (by decide : 0<2)).mp h.2.1
  have := mt (exact_two (b:=72761) (by decide : 0<3)).mpr
    (show count 17 72761 3≠2 from by omega)
  refine ⟨by omega,?_⟩
  exact fun e => no_late_72761 ⟨_,(test _).mp e⟩

theorem raw_row (n : ℕ) :
    defect (atRow count16 n) (atRow fit16 n)=0 :=
  (defect_iff _ _).mpr ⟨Window.Turn.shift 16 n,rfl,rfl⟩

theorem honest_control :
    Extra 33 16 ∧ bill 32≠0 ∧ defect (atRow count16 33) (atRow fit16 33)=0 ∧
    recover (atRow count16 33) (atRow fit16 33)=33 :=
  ⟨early_control.1,center_control,raw_row _,on_row _⟩

end Window.FixedPair
