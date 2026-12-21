import Whole
import PaceMass

/- All transfers take place on ordinary, equally priced branches.
   Their signed effects add. Whole.indivisible was necessary here:
   neutrality by itself would allow negative populations. -/
noncomputable section
namespace Concentrate
open Pattern Flow GapWord Hidden Finset Masks TwoPaths Whole
variable {N t D : ℕ} {w : Rates}

def design (N : ℕ) (w : Rates) : Tree := fun p => factor N p * weight w p

theorem fair (a : TwoEnds.present w (N+3) (TwoEnds.capacity (N+3)))
    (p : Word) (z : shift N p≠0) :
    weight w (false::p)=weight w (true::p) := by
  have info : ∃ i<N, p.length=i+3 ∧ last p=i+3 := by
    obtain ⟨i,l,rfl|rfl⟩ := point z
    · exact ⟨i,l,(width i).1,congrArg Prod.fst (report i).1⟩
    exact ⟨i,l,(width i).2,congrArg Prod.fst (report i).2⟩
  obtain ⟨i,l,len,date⟩ := info
  simp only [weight,List.length_cons,last,len,date]
  rw [Endpoints.snapshot a (by omega : i+3+1≤N+3) (by omega),
      Endpoints.snapshot a (by omega : i+3+1≤N+3) le_rfl]
  simp [Parking.blend,Settlement.stop]

theorem invisible (N n r f : ℕ) (l : r≤n) :
    (∑ p ∈ fibre n r f, factor N p) = (ways r f:ℝ) := by
  simp only [factor,sum_add_distrib]
  rw [sum_comm (s:=fibre n r f)]
  have g (j : ℕ) (_ : j∈range N) :
      (∑ p ∈ fibre n r f, Tilt.bias (first j) (recent j) p)=0 :=
    Tilt.invisible _ _ ((width j).1.trans (width j).2.symm)
      ((report j).1.trans (report j).2.symm) _ _ _ l
  rw [sum_eq_zero g,add_zero,sum_const,nsmul_eq_mul,mul_one,number _ _ _ l]

theorem all_clocks (a : TwoEnds.present w (N+3) (TwoEnds.capacity (N+3))) :
    Shows (design N w) w := by
  refine ⟨fun p => mul_nonneg (nonnegative _ _) (paid a.1 _),?_,?_⟩
  · intro p
    simp only [design,update,Tilt.sign,ite_true,Bool.false_eq_true,ite_false]
    rw [cylinder a.1 p]
    by_cases z : shift N p=0
    · rw [z];ring
    rw [fair a _ z]
    ring
  intro t r f l
  calc
    _ = ∑ p ∈ fibre t r f, factor N p * w t r := by
      refine sum_congr rfl fun p e => ?_
      obtain ⟨x,y,_⟩ := (member _ _ _ _).mp e
      rw [design,weight,x,y]
    _ = _ := by rw [← sum_mul,invisible N _ _ _ l,cell]

theorem all_units (N : ℕ) (a : Units.counted w t D) :
    Hidden.counted (design N w) t D := by
  have h := canonical_units a
  refine ⟨h.1,fun p l => ?_⟩
  obtain ⟨k,x⟩ := indivisible N p
  obtain ⟨j,y⟩ := h.2 p l
  exact ⟨k*j,by rw [design,mul_left_comm,y,x,Nat.cast_mul]⟩

theorem final (a : TwoEnds.present w (N+3) (TwoEnds.capacity (N+3))) (p : Word)
    (l : p.length=N+3) :
    (TwoEnds.capacity (N+3):ℝ)*design N w (true::p) = factor N p := by
  rw [design,update,still N p l.ge,mul_zero,add_zero,weight,last,List.length_cons,l,
    mul_left_comm,PaceMass.final_unit a,mul_one]

end Concentrate
