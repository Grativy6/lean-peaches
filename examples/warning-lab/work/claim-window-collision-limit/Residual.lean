import Homogeneous

namespace Window.FixedPair
open Window.PrimeBand Window.Turn

def checkAt (n d : ℤ) (t : Tape) (y : ℤ) :=
  hom n d t - d^degree t*y

def defect (a v : ℤ) :=
  let n := top a v
  let d := bottom a v
  Nat.gcd (checkAt n d count16 a).natAbs (checkAt n d fit16 v).natAbs

variable {q i : ℕ} {x a v n d : ℤ}

theorem vanishes {t : Tape} (same : x*d ≡ n [ZMOD (q:ℤ)])
    (h : value x t ≡ a [ZMOD (q:ℤ)]) :
    q ∣ (checkAt n d t a).natAbs := by
  have step := (preserve_hom same (Int.ModEq.refl d) t).symm
  rw [scaled] at step
  exact Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp (step.trans (h.mul_left _)).symm)

theorem divides (fit : Fits q a v i) : q∣defect a v :=
  Nat.dvd_gcd (vanishes fit.relate fit.1) (vanishes fit.relate fit.2)

theorem no_false_root {t : Tape} (ne : d≠0) (root : x*d=n)
    (zero : checkAt n d t a=0) : value x t=a := by
  rw [checkAt,←root,scaled,sub_eq_zero] at zero
  exact mul_left_cancel₀ (pow_ne_zero _ ne) zero

theorem defect_complete (zero : defect a v=0) :
    ∃ x : ℤ, value x count16=a ∧ value x fit16=v := by
  let n := top a v
  let d := bottom a v
  have left : checkAt n d count16 a=0 :=
    Int.natAbs_eq_zero.mp (zero_dvd_iff.mp (by rw [←zero];exact Nat.gcd_dvd_left _ _))
  have right : checkAt n d fit16 v=0 :=
    Int.natAbs_eq_zero.mp (zero_dvd_iff.mp (by rw [←zero];exact Nat.gcd_dvd_right _ _))
  have eq := sub_eq_zero.mp left
  rw [top_degree] at eq
  have ok : 0<n.gcd d := by
    rw [Int.gcd_eq_natAbs,Nat.gcd_comm]
    exact shared_positive _ _
  have dv : d ∣ n := integral ok eq
  have ne : d≠0 := by
    intro z
    have t : n=0 := by rwa [z,zero_dvd_iff] at dv
    exact not_both a v ⟨by change (29:ℤ) ∣ d;rw [z];exact dvd_zero _,
      by change (29:ℤ) ∣ n;rw [t];exact dvd_zero _⟩
  have use : n/d*d=n := Int.ediv_mul_cancel dv
  exact ⟨_,no_false_root ne use left,no_false_root ne use right⟩

theorem defect_iff (a v : ℤ) :
    defect a v=0 ↔ ∃ x : ℤ, value x count16=a ∧ value x fit16=v := by
  refine ⟨defect_complete,?_⟩
  rintro ⟨x,rfl,rfl⟩
  unfold defect
  dsimp only
  rw [←universal]
  simp only [checkAt,scaled,sub_self,Int.natAbs_zero,Nat.gcd_zero_right]

theorem any_precision (h : ∀ q : ℕ, ∃ n, Fits q a v n) :
    defect a v=0 := by
  obtain ⟨_,f⟩ := h (defect a v+1)
  exact Nat.eq_zero_of_dvd_of_lt (divides f) (Nat.lt_succ_self _)

theorem fails (q : ℕ) (nonzero : defect a v≠0) (large : defect a v < q) :
    ¬∃ n, Fits q a v n := by
  rintro ⟨n,f⟩
  exact large.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) (divides f))

end Window.FixedPair
