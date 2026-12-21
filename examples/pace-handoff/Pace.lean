import Endpoints

/- Two clocks and a pace display. r dates the latest change, f counts
   changes. A hold leaves both alone. A change at t+1 makes the
   display (t+1,f+1). The detector compares the two ratios exactly.
   It is armed once the old pace exists and the finished input
   contains both a change and a hold. -/
noncomputable section
namespace Pace
open Pattern Flow TwoEnds
variable {t n D r f : ℕ} {w : Rates}

/-- Number of flag histories is positive and the old pace exists.
    There must be at least one hold before the terminal change. -/
def armed (t r f : ℕ) := 0<f ∧ f≤r ∧ r≤t ∧ f<t

def rate (r f : ℕ) : ℝ := (f:ℝ)/r

def loss (w : Rates) (t r f : ℕ) := cell w t r f - cell w (t+1) r f

/-- The reader has only the pace immediately before and after.
    It must distinguish a change from leaving the pace alone. -/
def sensitive (w : Rates) (t : ℕ) :=
  ∀ r f, r≤t → 0<f → f<t → 0<loss w t r f → rate r f≠rate (t+1) (f+1)

/-- Every count already seen can be extended to an input on which
    there is a previous pace and at least one hold. -/
def room (n t : ℕ) :=
  n≤t ∧ ∀ f, f≤n → ∃ more, more≤t-n ∧ 0<f+more ∧ f+more<t

def accepts (n : ℕ) (w : Rates) (t D : ℕ) :=
  room n t ∧ present w t D ∧ sensitive w t

def optimum (n : ℕ) (w : Rates) (t D : ℕ) :=
  accepts n w t D ∧ ∀ v j E, accepts n v j E → D≤E

theorem available : room n t ↔ n<t ∧ 2≤t := by
  constructor
  · rintro ⟨_,g⟩
    obtain ⟨a,_,_,u⟩ := g n le_rfl
    obtain ⟨b,_,x,y⟩ := g 0 (by omega)
    omega
  rintro ⟨p,l⟩
  refine ⟨p.le,fun f a => ?_⟩
  by_cases e : f=0
  · exact ⟨1,by omega,by omega,by omega⟩
  exact ⟨0,by omega,by omega,by omega⟩

theorem paid (a : Law w) (l : r≤t) :
    loss w t r f=(ways r f:ℝ)*w (t+1) (t+1) := by
  rw [loss,cell,cell,Flow.split a _ _ l]
  ring

theorem occupied (a : Law w) (v : 0<w (t+1) (t+1)) (l : r≤t) (u : 0<f) :
    0<loss w t r f ↔ f≤r := by
  rw [paid a l]
  constructor
  · intro h
    by_contra! z
    rw [Pattern.absent z,Nat.cast_zero,zero_mul] at h
    exact lt_irrefl _ h
  intro b
  apply mul_pos _ v
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  exact_mod_cast Nat.choose_pos (show i≤j by omega)

theorem equal (ok : armed t r f) :
    rate r f=rate (t+1) (f+1) ↔ f*(t+1)=(f+1)*r := by
  have a : 0<r := ok.1.trans_le ok.2.1
  unfold rate
  rw [div_eq_div_iff (by positivity) (by positivity)]
  norm_cast

/-- The direct test contains only clock updates and products. -/
def visible (t : ℕ) := ∀ r f, armed t r f → f*(t+1)≠(f+1)*r

theorem guard (a : Law w) (v : 0<w (t+1) (t+1)) :
    sensitive w t ↔ visible t := by
  constructor
  · intro q r f c e
    obtain ⟨p,b,j,l⟩ := c
    exact q r f j p l ((occupied a v j p).mpr b) ((equal ⟨p,b,j,l⟩).mpr e)
  intro h r f j p l s
  have c : armed t r f := ⟨p,(occupied a v j p).mp s,j,l⟩
  exact mt (equal c).mp (h _ _ c)

end Pace
