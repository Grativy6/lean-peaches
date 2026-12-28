import Blocks
namespace Clues
open TwoCovers ThreeCovers
variable {e : Bool} {m d h a s i t j : Nat} {f : Album} {p : Mask}

/-- At minimum size, any disjoint assignment of enough witnesses must
fill every place and have the same number of witnesses per row. -/
theorem saturate {g : Nat → Count} {v : Count} {b : Nat}
    (row : ∀ i<d, b ≤ sum m (g i))
    (col : ∀ j<m, sum d (fun i => g i j) ≤ v j)
    (top : sum m v ≤ d*b) :
    (∀ i<d, sum m (g i)=b) ∧ (∀ j<m, sum d (fun i => g i j)=v j) := by
  have c := le col
  rw [flip_sum] at c
  constructor
  · intro i I
    have z : sum d (fun i => sum m (g i)) ≤ sum d (fun _ => b) := by rw [const];omega
    exact (tight row z i I).symm
  · apply tight col
    rw [flip_sum];exact Nat.le_trans top (lower row)

def mass (d a : Nat) (f : Album) (i : Nat) := entries (group d a f i)
def whole : Mask := fun _ => true
theorem all_width (m : Nat) : Width m whole=m := by
  change sum m (fun _ => 1)=m
  simpa using const m 1

theorem packed (L : leaks e m d h s 0 f) (M : m=2*(d*h)+1) :
    (∀ i<d,Width m (group d 0 f i)=2*h) ∧
    ∀ j<m,sum d (fun i => mass d 0 f i j)=asN (away whole 0 j) := by
  refine saturate (m:=m) (g:=mass d 0 f) (b:=2*h) (v:=entries (away whole 0))
    (fun i I => use_group L I) ?_ ?_
  · intro j J
    have hit (i : Nat) (z : 0<mass d 0 f i j) : group d 0 f i j=true := by
      unfold mass entries asN at z
      split at z <;> first | assumption | omega
    apply single
    · intro _ _; unfold mass entries asN;split <;> omega
    · intro i t I _ X Y
      exact single_group L.1 J (hit i X) (hit t Y) I
    · intro i _
      unfold mass entries group away whole
      cases Keep d f i j <;> cases j <;> simp [asN]
  · change Width m (away whole 0) ≤ _
    have u : Width m (away whole 0)+1=m := by
      have v : sum m (mark 0)=1 := by rw [at_mark,ite_eq_left (by omega : 0<m)]
      change sum m _ + 1 = m
      refine (congrArg (fun x => sum m (entries (away whole 0)) + x) v.symm).trans ?_
      rw [← sum_add]
      have E : sum m (fun j => entries (away whole 0) j + mark 0 j) = Width m whole := by
        apply equal
        intro j _
        cases j <;> simp [whole,entries,away,mark,asN]
      exact E.trans (all_width _)
    rw [Nat.mul_left_comm]
    omega

theorem odd_exact (L : leaks e (2*(d*h)+1) d h s 0 f) (i : Nat)
    (I : i ≤ 2*(d*h)+1) (O : i%2=1) :
    ∀ t<d, diff (2*(d*h)+1) (Keep d f t) s 0 i=h := by
  let m := 2*(d*h)+1
  let g : Nat → Count := fun t => entries (rivals (Keep d f t) s 0 i)
  let v := entries (rivals whole s 0 i)
  have row (t : Nat) (T : t<d) : h ≤ sum m (g t) := weak (L.2 t T) i I
  have col (j : Nat) (J : j<m) : sum d (fun t => g t j) ≤ v j := by
    have hit (t : Nat) (z : 0<g t j) : group d 0 f t j=true := by
      unfold g entries asN at z
      have yes : rivals (Keep d f t) s 0 i j=true := by split at z <;> first | assumption | omega
      have k := (Bool.and_eq_true_iff.mp yes)
      have ne : j≠0 := by
        rintro rfl
        simp [other] at k
      simp [group,away,k.1,ne]
    apply single
    · intro _ _; unfold g entries asN;split <;> omega
    · intro x y X _ U V
      exact single_group L.1 J (hit x U) (hit y V) X
    · intro t _
      unfold g v entries rivals whole
      cases Keep d f t j <;> cases other s 0 i j <;> decide
  have A := pair_count (p:=whole) (t:=d*h) s (fun _ _ => rfl) O
  rw [all_width,show asN (whole 0)=1 from rfl] at A
  have top : sum m v ≤ d*h := by
    change diff (2*(d*h)+1) whole s 0 i ≤ d*h
    omega
  exact (saturate row col top).1

theorem together_forced (L : leaks e (2*(d*h)+1) d h s 0 f) (I : i<d) :
    paired (2*(d*h)+1) (Keep d f i) := by
  intro t T
  have a := odd_exact L (2*t+1) (by omega) (by omega) i I
  have b := odd_exact L (2*t+3) (by omega) (by omega) i I
  have x := move (2*(d*h)+1) s (2*t+1) (Keep d f i) (by omega) (by omega)
  have y := move (2*(d*h)+1) s (2*t+2) (Keep d f i) (by omega) T
  rw [show (2*t+1)%2=1 by omega] at x
  rw [show (2*t+2)%2=0 by omega] at y
  rw [show 2*t+1+1=2*t+2 by omega] at x
  rw [show 2*t+2+1=2*t+3 by omega] at y
  cases u : Keep d f i (2*t+1) <;> cases v : Keep d f i (2*t+2) <;>
    simp only [u,v,asN,Bool.false_eq_true,ite_true,ite_false,Nat.zero_ne_one,Nat.one_ne_zero] at x y <;> first | rfl | omega
end Clues
