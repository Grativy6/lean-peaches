import Equivalence
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/- An a priori deadline for a fixed integer target. A nonzero
   resultant gives an explicit depth for the existing program. -/
noncomputable section
namespace Window.Settling
open Window.K Window.Warning Window.Census Window.Cover Window.Block
open Polynomial

def level (k y : ℕ) := cleared k - C ((k.factorial:ℤ)*y)

def testNumber (k y : ℕ) : ℤ :=
  resultant (level k y) (cleared k).derivative k (k-1)

def deadline (k y : ℕ) := 2*(k.log2+((testNumber k y).natAbs.trailingZeros+1))

theorem level_degree (k y : ℕ) (pos : 0<k) :
    (level k y).Monic ∧ (level k y).natDegree=k := by
  have lt : (C ((k.factorial:ℤ)*y)).natDegree < (cleared k).natDegree := by
    rw [natDegree_C,(cleared_degree k).2]
    exact pos
  exact ⟨(cleared_degree k).1.sub_of_left (degree_lt_degree lt),
    (natDegree_sub_eq_left_of_natDegree_lt lt).trans (cleared_degree k).2⟩

theorem near_divides {k y q n : ℕ} (hk : 0<k) (h : Near k y q n) :
    (2:ℤ)^q ∣ testNumber k y := by
  have d : (cleared k).derivative.natDegree ≤ k-1 := by
    rw [natDegree_derivative,(cleared_degree k).2]
  obtain ⟨u,v,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant (level k y) _
    (level_degree k y hk).2.le d (.inl (Nat.ne_of_gt hk))
  have a := congrArg (eval (n:ℤ)) e
  rw [eval_add,eval_mul,eval_mul,eval_C,level,eval_sub,eval_C] at a
  exact (dvd_add (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left h.2 _)).trans (dvd_of_eq a)

theorem decision {k y : ℕ} (hk : 0<k) (valid : testNumber k y ≠ 0) :
    ∃ c, forest k (deadline k y) y = some c := by
  apply finite_at hk
  intro n h
  have d := near_divides hk h
  rw [cast_twos] at d
  exact (true_depth (Int.natAbs_pos.mpr valid)).2 d

theorem by_deadline {k y : ℕ} (hk : 0<k) (valid : testNumber k y ≠ 0) :
    ∀ b ≥ deadline k y, ∀ x, y ≡ x [MOD 2^deadline k y] →
      (rows k b x).card = now k (deadline k y) y := by
  obtain ⟨c,h⟩ := decision hk valid
  intro b hb x he
  exact (whole h b x hb he).trans
    ((now_exact k (deadline k y) y).trans (whole h _ _ le_rfl (Nat.ModEq.refl _))).symm

theorem fixed_constant {k y : ℕ} (hk : 0<k) (valid : testNumber k y ≠ 0) :
    Fixed k (fun _ => y) :=
  ⟨_,_,by unfold deadline;omega,by_deadline hk valid⟩

theorem settled_of_test {k : ℕ} (hk : 0<k) (valid : testNumber k 0 ≠ 0) :
    ∃ J c, Settled k J c := by
  have coh : Stream (fun _ => 0) := fun _ _ _ => Nat.ModEq.refl _
  obtain ⟨b,pos,small⟩ := (below_iff_fixed hk coh).mpr (fixed_constant hk valid)
  exact (settled_iff k hk).mpr ⟨b,pos,by rwa [now_exact]⟩

end Window.Settling
