import Separated
noncomputable section
namespace Window.PowerGap
open Finset

variable {N d x q p B t : ℕ}

def rem (N d x : ℕ) : ℚ := (N:ℚ)/(d*x:ℚ) - (↑(N/(d*x)) : ℚ)
def bias (N d x : ℕ) : ℚ := 2*rem N d x-1

theorem rem_range (N : ℕ) (pd : 0<d) (px : 0<x) :
    0≤rem N d x ∧ rem N d x≤1 := by
  have u : (0:ℚ)<d*x := by positivity
  have a := Nat.div_mul_le_self N (d*x)
  have b : N<(N/(d*x)+1)*(d*x) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  rw [rem,sub_nonneg,le_div_iff₀ u,sub_le_iff_le_add,div_le_iff₀ u,add_comm (1:ℚ)]
  exact ⟨by exact_mod_cast a,by exact_mod_cast b.le⟩

theorem bias_limit (N : ℕ) (pd : 0<d) (px : 0<x) :
    |bias N d x|≤1 := by
  rw [bias,abs_le];constructor <;> linarith [(rem_range N pd px).1,(rem_range N pd px).2]

theorem tangent_error (h : Close B N (d*x^2) q p) (pd : 0<d) (px : 0<x)
    (ht : t<q) :
    |(t:ℚ)*(p-(q:ℚ)*N/(d*(x:ℚ)^2))|≤1 := by
  have low : (B:ℚ)*(q*N:ℚ)≤B*(p*(d*(x:ℚ)^2))+d*(x:ℚ)^2 := by
    exact_mod_cast h.below
  have high : (B:ℚ)*(p*(d*(x:ℚ)^2))≤B*(q*N:ℚ)+d*(x:ℚ)^2 := by
    exact_mod_cast h.above
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg t : (0:ℚ)≤t)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (t:ℚ)≤B by exact_mod_cast ht.le.trans h.fits) (abs_nonneg _))
  rw [←abs_of_nonneg (Nat.cast_nonneg B : (0:ℚ)≤B),←abs_mul,abs_le]
  constructor <;> field_simp <;> linarith

theorem curvature_error (h : Close B N (d*x^2) q p) (pd : 0<d) (px : 0<x)
    (ht : t<q) (room : B^3*N≤d*x^3) :
    (q:ℚ)*N*t^2/(d*x^2*(x+t):ℚ)≤1 := by
  have bound : q*N*t^2 ≤ d*x^2*(x+t) := by
    calc
      _ ≤ B*N*B^2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ h.fits)
        (Nat.pow_le_pow_left (ht.le.trans h.fits) _)
      _ = B^3*N := by ring
      _ ≤ _ := room.trans (by rw [pow_succ _ 2,←mul_assoc];exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast bound

theorem chunk (h : Close B N (d*x^2) q p) (cop : q.Coprime p) (pd : 0<d)
    (px : 0<x) (room : B^3*N≤d*x^3) :
    |∑ t∈range q,bias N d (x+t)| ≤ 9 := by
  let v (t : ℕ) := q*(N/(d*(x+t)))+p*t
  have code (t) : v t ≡ p*t [MOD q] := by
    rw [Nat.ModEq,show v t=p*t+q*(N/(d*(x+t))) by unfold v;omega,
      Nat.add_mul_mod_self_left]
  apply squeezed h.positive (fun i => rem N d (x+i)) ((q:ℚ)*N/(d*x:ℚ)) (lattice cop code)
  intro t ht
  have gt := mem_range.mp ht
  have a := tangent_error h pd px gt
  have b := curvature_error h pd px gt room
  obtain ⟨l,r⟩ := rem_range N pd (show 0<x+t by omega)
  refine ⟨l,r,?_⟩
  have formula :
      (q:ℚ)*rem N d (x+t)+v t-(q:ℚ)*N/(d*x:ℚ) =
        t*(p-(q:ℚ)*N/(d*(x:ℚ)^2)) + (q:ℚ)*N*t^2/(d*x^2*(x+t):ℚ) := by
    unfold v rem
    push_cast
    field_simp
    ring
  rw [formula]
  apply le_trans (abs_add_le _ _)
  rw [abs_of_nonneg (by positivity : 0≤(q:ℚ)*N*t^2/(d*x^2*(x+t):ℚ))]
  linarith

end Window.PowerGap
