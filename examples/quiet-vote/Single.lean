import Recipient

/- Count D = 2^N k + 1 equally weighted cases at one horizon.
   k is the common number of ordinary copies. The spare can go
   to either of the one-pattern rows. No benchmark here. -/
noncomputable section
namespace Single
open Pattern Flow Reserve Floor Settlement Units
variable {k N : ℕ}

def population (N k : ℕ) := 2^N*k+1
def vote (N k : ℕ) : ℝ := 1/(population N k:ℝ)
def plan (N k r : ℕ) := Parking.blend r (vote N k)

theorem pos (N k) : 0<vote N k := by
  unfold vote population
  positivity

theorem small (N : ℕ) (hk : 0<k) : vote N k<1 := by
  unfold vote
  have g : 1 < population N k := Nat.lt_succ_of_le
    (Nat.mul_pos (by positivity) hk)
  have v : (1:ℝ)<population N k := by exact_mod_cast g
  exact (div_lt_iff₀ (by linarith : (0:ℝ)<population N k)).mpr (by linarith)

theorem works (N r) (hk : 0<k) :
    Law (plan N k r) ∧ positive (plan N k r) :=
  ⟨Parking.legal r (pos _ _).le (small N hk).le,fun _ _ p => Parking.full r (pos _ _).le (small N hk) p⟩

theorem ordinary (N k) : (population N k:ℝ)*((1-vote N k)*fair N)=k := by
  have z : (0:ℝ)<population N k := by unfold population;positivity
  rw [← mul_assoc,mul_sub,vote,mul_one,mul_one_div_cancel z.ne']
  unfold population
  push_cast
  rw [add_sub_cancel_right,mul_right_comm,Flow.inverse,one_mul]

theorem cases_at (N k r i) (u : r≤N) (e : size r=1) :
    (population N k:ℝ)*plan N k r N i = (k:ℝ)+(if i=r then 1 else 0) := by
  have z : (0:ℝ)<population N k := by unfold population;positivity
  unfold plan Parking.blend
  rw [mul_add,ordinary,← mul_assoc,vote,mul_one_div_cancel z.ne',one_mul,stop,
      ite_eq_right (not_lt.mpr u),e]
  simp

theorem counted_at (N k r) (u : r≤N) (e : size r=1) :
    counted (plan N k r) N (population N k) := by
  refine ⟨by unfold population;omega,?_⟩
  intro i _
  exact ⟨k+(if i=r then 1 else 0),by rw [cases_at _ _ _ _ u e];split <;> simp⟩

theorem first (hk : 0<k) (hn : 0<N) :
    (∀ x, forces (plan N k 0) N x ↔ x≤vote N k) ∧
    (∀ x, forcesAt (plan N k 0) N 0 x ↔ x≤vote N k) ∧
    (∀ x, forces (plan N k 1) N x ↔ x≤vote N k) ∧
    (∀ x, forcesAt (plan N k 1) N 0 x ↔ x≤0) := by
  have a := (works N 0 hk).1
  have b := (works N 1 hk).1
  have e : ∀ r j, r≤N → j≤N → j≠r → light (plan N k r) N j := by
    intro r j u v ne
    refine ⟨v,?_⟩
    intro i _
    have z := pos N k
    have t := size_pos r
    simp only [plan,Parking.blend,stop,ite_eq_right (not_lt.mpr u),ite_eq_right ne,mul_zero,add_zero]
    apply le_add_of_nonneg_right
    split <;> positivity
  have m := e 0 1 (by omega) hn (by omega)
  have p := e 1 0 hn (by omega) (by omega)
  have f : (2:ℝ)^N*((1-vote N k)*fair N)=1-vote N k := by
    rw [mul_left_comm,Flow.inverse,mul_one]
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [total_floor a m]
    simp [plan,Parking.blend,stop,f]
  · rw [row_floor a m (Nat.zero_le _)]
    simp [plan,Parking.blend,stop,size]
  · rw [total_floor b p]
    simp [plan,Parking.blend,stop,show ¬N<1 by omega,f]
  · rw [row_floor b p (Nat.zero_le _),sub_self,mul_zero]

end Single
