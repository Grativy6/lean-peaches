import BoxCollision
noncomputable section
namespace Window.FiniteHits
open Polynomial

theorem spare_room (k h t : ℕ) (pos : 0<t) :
    let d := (16*k+1)*t
    let E := (h+2)*(16*k+2)+2
    let L := (16*k+1)*E*t
    let s := d+1+L+(h+1)*(d+1)
    (s+2)*k*(32*t) < 2*(L*(d+1)) := by
  intro d E L s
  have r : d+1 ≤ (16*k+2)*t := by unfold d;nlinarith
  have u : s+2 ≤ L+E*t := by
    calc
      s+2 = L+(h+2)*(d+1)+2 := by unfold s;ring
      _ ≤ L+(h+2)*((16*k+2)*t)+2*t := by gcongr;omega
      _ = _ := by unfold E;ring
  have p : 0 < 2*E*t*t := by unfold E;positivity
  apply lt_of_le_of_lt (Nat.mul_le_mul_right (32*t) (Nat.mul_le_mul_right k u))
  have e : 2*(L*(d+1)) = (L+E*t)*k*(32*t)+2*E*t*t+2*L := by
    unfold d L
    ring
  rw [e]
  omega

-- H depends on F, never on t or either of the two hits.
theorem auxiliary (F : ℤ[X]) (k : ℕ) (mon : F.Monic) (deg : F.natDegree=k)
    (pk : 0<k) : ∃ H : ℕ, ∀ t : ℕ, 0<t →
    ∃ A B : ℤ[X], Box A ((16*k+1)*t) (2^(H*t)) ∧ Box B ((16*k+1)*t) (2^(H*t)) ∧
      (A≠0 ∨ B≠0) ∧ Diagonal F (32*t) A B := by
  obtain ⟨h,b⟩ := input_height F
  let K := (16*k+1)*((h+2)*(16*k+2)+2)
  refine ⟨K+1,?_⟩
  intro t pt
  obtain ⟨A,B,sa,sb,ne,diag⟩ := collision mon deg pk b rfl (spare_room k h t pt)
  have pay : 2^(K*t+1) ≤ 2^((K+1)*t) := Nat.pow_le_pow_right (by decide) (by
    rw [Nat.add_mul,one_mul]
    omega)
  exact ⟨A,B,sa.widen le_rfl pay,sb.widen le_rfl pay,ne,diag⟩

end Window.FiniteHits
