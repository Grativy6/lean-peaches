import Bands
namespace Roster
def step (L t : Nat) := 2*L-(2*t+1)
def skew (L t x y : Nat) := (x+step L t*y)%marks L (2*t+1)

variable {L t x u y v j : Nat}

theorem oddSize (cap : 2*t+1≤L) : marks L (2*t+1)=step L t*t+(L-t) := by
  have h : (2*t+1)*(2*t+1)=2*(2*t*(t+1))+1 := by grind
  have positive := Nat.mul_le_mul_right t (show 2*t+1≤2*L by omega)
  have r : (2*t+1)*L+(2*t+1)*t+t=2*L*t+L+2*t*(t+1) := by grind
  unfold marks step;rw [h,Nat.sub_mul];omega

theorem base (cap : 2*t+1≤L) : L≤marks L (2*t+1) := by
  rw [oddSize cap]
  have : 1≤step L t := by unfold step;omega
  have p := Nat.mul_le_mul_right t this
  rw [Nat.one_mul] at p;omega

theorem skewFits (cap : 2*t+1≤L) (x y : Nat) :
    skew L t x y<marks L (2*t+1) :=
  Nat.mod_lt _ (Nat.lt_of_lt_of_le (by omega) (base cap))

-- For each possible positive change of row, the horizontal allowance
-- cannot reach either of the two neighboring multiples of the period.
theorem interval (cap : 2*t+1≤L) (pos : 0<j) (lt : j<2*t+1) :
    let a := step L t
    let m := marks L (2*t+1)
    (L≤a*j ∧ a*j+L≤m+j) ∨ (m+L≤a*j+j ∧ a*j+L≤2*m) := by
  dsimp only
  have s : step L t+2*t+1=2*L := by unfold step;omega
  have e := oddSize cap
  have val : L≤step L t := by omega
  by_cases le : j≤t
  · left
    have lo := Nat.mul_le_mul_left (step L t) (show 1≤j by omega)
    rw [Nat.mul_one] at lo
    have hi := Nat.mul_le_mul_right (t-j) (show 1≤step L t by omega)
    have h := Nat.mul_le_mul_left (step L t) le
    rw [Nat.one_mul,Nat.mul_sub] at hi;omega
  · right
    have lo := Nat.mul_le_mul_left (step L t) (show t+1≤j by omega)
    rw [Nat.mul_succ] at lo
    have hi := Nat.mul_le_mul_left (step L t) (show j≤2*t by omega)
    rw [show 2*t=t+t by omega,Nat.mul_add] at hi;omega

theorem skewSafe (cap : 2*t+1≤L) (le : y≤v) (short : gap y v<2*t+1)
    (nearby : gap x u+gap y v<L) (same : skew L t x y=skew L t u v) : x=u ∧ y=v := by
  unfold skew at same
  have m := base cap
  unfold gap at nearby short
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · subst v;have := closeMod (by unfold gap;omega) same
    exact ⟨by omega,rfl⟩
  have factor : step L t*v=step L t*y+step L t*(v-y) := by
    rw [←Nat.mul_add,show y+(v-y)=v by omega]
  rcases interval cap (j:=v-y) (by omega) (by omega) with ⟨p,q⟩|⟨p,q⟩
  · exact (noWrap (by omega) (by omega) same).elim
  · rw [←Nat.add_mod_right (x+step L t*y) (marks L (2*t+1))] at same
    exact (noWrap (by omega) (by omega) same).elim

end Roster
