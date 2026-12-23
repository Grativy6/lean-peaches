import PairRecipe
import SquareChart

namespace Window.Nineteen
open Window.Fold Window.PrimeBand Window.Turn Window.FixedPair Polynomial

def scale : ℤ := Window.Turn.norm 16
def tape : Tape :=
  [0, 84249614190958484, 554774519672650913, 2435410243086188544, 8018721808371941376, 21121395379824230400, 46333415075576545280, 87265420216443076608, 144533396506425884672, 205281846472527052800, 270243674778502430720, 432694499692696829952, 157803846095791587328, 0, 2595663906432251330560, -3481243356862078255104, 2755984324182478618624]

def curve : Curve := ⟨19,0,4,13,tape,11,by decide⟩

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

theorem examples :
    ∀ t : Fin 17, value (38*t.val-3:ℤ) count16 =
      scale*32+361*curve.read t.val := by decide +kernel

noncomputable def model : ℤ[X] :=
  C (scale*32)+C 361*((C 4*X+C 13*X^2)+C 19*ofTape tape)

theorem read_model (x : ℤ) : model.eval x = scale*32 + 361*curve.read x := by
  simp only [model,eval_add,eval_C,eval_mul,eval_X,eval_pow,eval_tape,curve,
    Curve.read,zero_add]

theorem model_size : model.natDegree≤16 := by
  have a : (ofTape tape).natDegree≤16 := (tape_cost _).trans (by decide)
  have b : (C (4:ℤ)*X+C 13*X^2).natDegree≤16 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  exact (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C];omega)
    ((natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans
      (max_le b ((natDegree_C_mul_le _ _).trans a)))))

theorem expansion (x : ℤ) :
    value (38*x-3) count16 = scale*32+361*curve.read x := by
  let c := C (38:ℤ)*X-C 3
  let f := (ofTape count16).comp c-model
  have a : (ofTape count16).natDegree≤16 := (tape_cost _).trans (by decide)
  have b : c.natDegree≤1 := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have deg : f.natDegree<17 :=
    lt_of_le_of_lt ((natDegree_sub_le _ _).trans
      (max_le (natDegree_comp_le.trans (Nat.mul_le_mul a b)) model_size)) (by decide)
  have z : f=0 := by
    apply samples_suffice deg
    intro i
    simp only [f,c,eval_sub,eval_comp,eval_mul,eval_C,eval_X,eval_tape,read_model,
      examples i,sub_self]
  have h := congrArg (eval x) z
  simpa only [f,c,eval_sub,eval_comp,eval_mul,eval_C,eval_X,eval_tape,read_model,
    eval_zero,sub_eq_zero] using h

theorem at_five (i : ℕ) :
    atRow count16 (5+19*i)=scale*32+361*curve.read i := by
  rw [←expansion,atRow,shift]
  push_cast
  ring_nf

theorem curve_digit (t : ℤ) : curve.read t ≡ 4*t + 13*t^2 [ZMOD 19] := by
  change 0 + 4*t + 13*t^2 + 19*value t tape ≡ _ [ZMOD 19]
  rw [zero_add,Int.modEq_iff_dvd]
  simp

end Window.Nineteen
