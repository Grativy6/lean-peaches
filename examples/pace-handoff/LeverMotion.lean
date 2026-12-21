import LeverUnique

/- Solve the forward recurrence. The closed form below mentions
   the stopping time as a proof witness. Neither Runs nor release
   receives it. Uniqueness then transfers the solution to any run. -/
noncomputable section
namespace LeverMotion
open Pattern Flow Settlement Lever PaceTrial
variable {x : ℝ} {n j t : ℕ}

def curve (x : ℝ) (t : ℕ) : Rates := fun k r =>
  (2*x)*stop (t+1) k r + (1-2*x)*stop 0 k r

theorem law (a : 0<x) (b : 2*x≤1) (t) : Law (curve x t) := by
  have s := Settlement.legal (t+1)
  have q := Settlement.legal 0
  refine ⟨by rw [curve,s.start,q.start];ring,?_,(transport _).mpr ?_⟩
  · intro k r u
    exact add_nonneg (mul_nonneg (by positivity) (s.nonneg _ _ u))
      (mul_nonneg (sub_nonneg.mpr b) (q.nonneg _ _ u))
  intro k r v
  unfold curve
  rw [Flow.split s k r v,Flow.split q k r v]
  ring

theorem active (a : 0<x) (b : 2*x≤1) (l : j≤t) : populated (curve x t) j := by
  intro r p
  have live : 0<stop (t+1) j r := by
    rw [stop,ite_eq_left (by omega : j<t+1)]
    exact pos _
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) live)
    (mul_nonneg (sub_nonneg.mpr b) ((Settlement.legal 0).nonneg _ _ p))

theorem early (x : ℝ) (l : j≤t) {r} (m : 0<r) : curve x t j r=2*x*fair j := by
  simp [curve,stop,show j<t+1 by omega,m.ne']

theorem idle (x : ℝ) (l : t<j) : curve x t j 0=1-2*x := by
  simp [curve,stop,size,show ¬j<t+1 by omega]

theorem late (x : ℝ) (l : t<j) {r} (m : 0<r) (z : r≠t+1) : curve x t j r=0 := by
  simp [curve,stop,show ¬j<t+1 by omega,z,m.ne']

theorem arrives (x : ℝ) (t : ℕ) : curve x t (t+1) (t+1)=2*x*fair t := by
  have e : ((2^t:ℕ):ℝ)⁻¹=fair t := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (eq_inv_of_mul_eq_one_right (Flow.inverse t)).symm
  simp only [curve,stop,lt_self_iff_false,ite_false,ite_true,
    Nat.not_lt_zero,Nat.succ_ne_zero,mul_zero,add_zero,size,e]

theorem part (x : ℝ) (l : 1≤j) (u : j<t) :
    curve x t (j+1) (j+1)=see (curve x t) j 1 1/2 := by
  rw [one _ l,early x u (by omega),early x u.le (by decide)]
  linarith [congrArg (fun y => 2*x*y) (half j)]

theorem forward (a : 0<x) (b : 2*x≤1) (n0 : 1≤n) (z : first n t) :
    Runs n x (curve x t) := by
  have u := Pace.available.mp z.1
  have at_mark := active a b u.1.le
  refine ⟨law a b t,?_,fun _ g l => part x g (by omega),?_⟩
  · rw [early x (by omega : 1≤t) (by decide : 0<1),fair,pow_one];ring
  intro j v
  rcases lt_trichotomy j t with r|rfl|r
  · have before : ¬fire (see (curve x t) n) (see (curve x t) j) := by
      rw [signal at_mark (active a b r.le) (by omega)]
      rintro ⟨w,g⟩
      exact r.not_ge (z.2.2 j (Pace.available.mpr ⟨w,by omega⟩) g)
    rw [release,ite_eq_right before]
    exact part x (by omega) r
  · have now := (signal at_mark (active a b le_rfl) (by omega)).mpr ⟨u.1,z.2.1⟩
    rw [release,ite_eq_left now,one _ (by omega),early x le_rfl (by decide),arrives]
  · rw [late x (show t<j+1 by omega) (by omega) (by omega),
      release,one _ (by omega),late x r (by decide) (by omega)]
    split <;> norm_num

end LeverMotion
