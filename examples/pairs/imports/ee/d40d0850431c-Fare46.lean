import Bill

/- Prices use the exponent of the leading bit, not the number of bits. -/
namespace Fare46

def fee (c u : ℕ) := (c*u+99)/100
def amount (u v t : ℕ) := (184*u+8832)*t+v+54
def feasible (c u v t : ℕ) :=
  2≤t ∧ amount u v t ≤ fee c v ∧ amount u v t ≤ (fee c u-3)*(5*t)
def universal (c : ℕ) :=
  ∀ u v : ℕ, 16982≤u → fee c u-3≤v → ∃ t, feasible c u v t

lemma raise {c b : ℕ} (le : c≤b) (u : ℕ) : fee c u≤fee b u :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _)

lemma cover {c u v : ℕ} (high : 3805≤c) (base : 16982≤u)
    (jump : fee c u-3≤v) : feasible c u v (v/(5*u)) := by
  have au : 3805*u ≤ 100*fee c u := by
    have := raise high u
    unfold fee at *
    omega
  have av : 3805*v ≤ 100*fee c v := by
    have := raise high v
    unfold fee at *
    omega
  let t := v/(5*u)
  have up : 0<5*u := by omega
  have t7 : 7≤t := (Nat.le_div_iff_mul_le up).mpr (by omega)
  have lo : 5*(u*t)≤v := by
    rw [←Nat.mul_assoc,Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have lt : v < (t+1)*(5*u) :=
    lt_of_not_ge fun e => (Nat.lt_succ_self t).not_ge ((Nat.le_div_iff_mul_le up).mpr e)
  have hi : 7*v ≤ 40*(u*t) := by
    nlinarith only [lt,Nat.mul_le_mul_left u t7]
  have ut := Nat.mul_le_mul_right t base
  have pay := Nat.mul_le_mul_right t (show 3805*u≤100*(fee c u-3)+300 by omega)
  change feasible c u v t
  refine ⟨by omega,?_,?_⟩
  · unfold amount
    nlinarith only [lo,ut,av,t7]
  · unfold amount
    nlinarith only [hi,ut,pay,t7]

def pinch (c : ℕ) := fee c 16982-3≤676000 ∧ ∀ t, ¬feasible c 16982 676000 t

lemma lower {c : ℕ} (low : c≤3804) : pinch c := by
  have a : fee c 16982≤645996 := raise low 16982
  have b : fee c 676000≤25715040 := raise low 676000
  refine ⟨by omega,?_⟩
  rintro t ⟨_,h,l⟩
  have p := l.trans (Nat.mul_le_mul_right (5*t) (show fee c 16982-3≤645993 by omega))
  unfold amount at h p
  omega

theorem price (c : ℕ) : universal c ↔ 3805≤c := by
  constructor
  · intro good
    by_contra! h
    obtain ⟨near,no⟩ := lower (by omega : c≤3804)
    obtain ⟨t,fit⟩ := good _ _ le_rfl near
    exact no t fit
  · exact fun high _ _ base jump => ⟨_,cover high base jump⟩

end Fare46
