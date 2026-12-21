import Observable

/- The weaker rule pairs f with r+1-f at fixed r. A deterministic
   change on the odd gaps sits exactly on that line at every horizon.
   Mix it with the fair law to keep every valid point positive. -/
noncomputable section
namespace Reflection
open Pattern Flow Observable Finset Moving

def mirrored (M : Clock) :=
  ∀ n r f : ℕ, r≤n → 1≤f → f≤r → M n r f=M n r (r+1-f)

def last (n : ℕ) := if n%2=0 then n-1 else n
def flips (n : ℕ) := (n+1)/2

def odd : Clock := fun n r f => if r=last n ∧ f=flips n then 1 else 0

theorem older (n : ℕ) : last n≤n := by unfold last;split <;> omega

theorem shape (n : ℕ) : last n=0 ∧ flips n=0 ∨ last n+1=2*flips n ∧ 0<flips n := by
  unfold last flips
  split <;> omega

theorem reflects : mirrored odd := by
  intro n r f l p q
  have := shape n
  unfold odd
  split <;> split <;> first | rfl | omega

theorem no_extra : supported odd := by
  intro n r f _ h
  have := shape n
  unfold odd
  rw [ite_eq_right (by omega)]

theorem balance : conserves odd := by
  intro n f _
  by_cases e : n%2=0
  · have nxt : last (n+1)=n+1 := by unfold last;split <;> omega
    have val : flips (n+1)=flips n+1 := by unfold flips;omega
    rw [sum_eq_single_of_mem (last n) (mem_range.mpr (Nat.lt_succ_of_le (older n)))]
    · have h : last n≠n+1 := by have := older n;omega
      simp [odd,nxt,val,h]
    intro i h ne
    have g := mem_range.mp h
    simp [odd,nxt,ne,show i≠n+1 by omega]
  have x : last (n+1)=last n := by unfold last;simp only [ite_eq_right e];split <;> omega
  have y : flips (n+1)=flips n := by unfold flips;omega
  simp [odd,x,y,show n+1≠last n by have := older n;omega]

theorem dissipates : clears odd := by
  intro r ε p
  have ne : r≠last (r+2) := by unfold last;split <;> omega
  exact ⟨r+2,by omega,by simpa [odd,ne] using p⟩

theorem holds (n r f : ℕ) (l : r≤n) : odd (n+1) r f ≤ odd n r f := by
  unfold odd last flips
  split_ifs <;> norm_num <;> omega

theorem symmetry (w : Rates) : mirrored (cell w) := by
  intro n r f l p q
  cases r with
  | zero => omega
  | succ r =>
    cases f with
    | zero => omega
    | succ f =>
      rw [show r+1+1-(f+1) = (r-f)+1 by omega]
      have g : ways (r+1) (r-f+1)=ways (r+1) (f+1) := Nat.choose_symm (by omega)
      rw [cell,cell,g]

def regular := cell (fun n _ => fair n)
def exampleLaw : Clock := fun n r f => (regular n r f + odd n r f)/2

theorem reflection : mirrored exampleLaw := by
  intro n r f l p q
  unfold exampleLaw regular
  rw [symmetry _ _ _ _ l p q,reflects _ _ _ l p q]

theorem conserved : conserves exampleLaw := by
  intro n f p
  unfold exampleLaw regular
  rw [fair_law.balance _ _ p,balance _ _ p,← sum_add_distrib,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem support : supported exampleLaw := by
  intro n r f l p
  rw [exampleLaw,regular,(mask fair_law).support n r f l p,no_extra _ _ _ l p]
  norm_num

theorem clears_every_row : clears exampleLaw := by
  intro r ε p
  obtain ⟨m,l,v⟩ := (whole_row.mp (by
    intro x g
    exact small r g : fades (fun n _ => fair n) r)) _ p
  let n := max m (r+2)
  have u : r≠last n := by unfold n last;split <;> omega
  have e : (∑ f ∈ range (r+1), exampleLaw n r f) =
      Settlement.observe (fun i _ => fair i) n r * (1/2) := by
    rw [Settlement.observe,← row_mass (fun i _ => fair i) n r, sum_mul]
    apply sum_congr rfl
    intro i _
    simp [exampleLaw,regular,odd,u,div_eq_mul_inv]
  have b := Moving.decreases fair_law l (le_max_left m (r+2))
  have y := mul_le_mul_of_nonneg_left b (size_pos r).le
  unfold Settlement.observe at v
  refine ⟨n,by unfold n;omega,?_⟩
  rw [e,Settlement.observe]
  unfold n
  linarith

theorem positive {n r f} (p : ways r f ≠ 0) : 0<exampleLaw n r f := by
  have b : 0<(ways r f:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero p
  have x := pos n
  have c : 0≤odd n r f := by unfold odd;split <;> norm_num
  unfold exampleLaw regular cell
  positivity

theorem start : exampleLaw 0 0 0=1 := by
  simp [exampleLaw,regular,cell,ways,odd,last,flips,fair]

theorem retention {n r : ℕ} (l : r≤n) (f : ℕ) :
    exampleLaw (n+1) r f ≤ exampleLaw n r f := by
  have a := old_shrinks fair_law l
  have b := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (ways r f))
  exact div_le_div_of_nonneg_right (add_le_add b (holds n r f l)) (by norm_num)

theorem normalized (n : ℕ) :
    (∑ r ∈ range (n+1), ∑ f ∈ range (r+1), exampleLaw n r f) = 1 := by
  have a : (∑ r ∈ range (n+1), ∑ f ∈ range (r+1), regular n r f)=1 := by
    simp only [regular,row_mass]
    exact total_one fair_law n
  have b : (∑ r ∈ range (n+1), ∑ f ∈ range (r+1), odd n r f)=1 := by
    rw [sum_eq_single_of_mem (last n) (mem_range.mpr (Nat.lt_succ_of_le (older n)))]
    · have u := shape n
      have e : flips n≤last n := by omega
      simp [odd,Nat.lt_succ_of_le e]
    intro i _ ne
    simp [odd,ne]
  simp only [exampleLaw,div_eq_mul_inv,← sum_mul,sum_add_distrib,a,b]
  norm_num

theorem fails : ¬ symmetric exampleLaw := by
  intro h
  have e := h 3 3 (by decide) 1 (by decide) (by decide)
  norm_num [exampleLaw,regular,cell,ways,odd,last,flips,fair,Nat.choose] at e

end Reflection
