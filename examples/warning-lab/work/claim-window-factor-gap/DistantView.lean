import WithinEnding
noncomputable section
namespace Window.FactorGap
open Finset Window.K Window.Warning Window.Center

variable {s n d b : ℕ}

theorem frequency (f : ℕ → ℕ) (d m x : ℕ)
    (rep : ∀ j, f (j+d)=f j) (test : ∀ i, ∑ j∈range m,f (i+j)=x) :
    m ∣ d*x := by
  have same (j : ℕ) : ∑ i∈range d, f (i+j)=∑ i∈range d,f i := by
    have e : (∑ i∈range (j+d),f i)=∑ i∈range (d+j),f i := by rw [Nat.add_comm j d]
    rw [sum_range_add,sum_range_add] at e
    have a : (∑ i∈range j,f (d+i))=∑ i∈range j,f i := by
      exact sum_congr rfl (fun i _ => by rw [Nat.add_comm d,rep])
    rw [a,add_comm (∑ i∈range d,f i)] at e
    rw [←Nat.add_left_cancel e]
    exact sum_congr rfl fun i _ => by rw [Nat.add_comm]
  refine ⟨∑ i∈range d,f i,?_⟩
  have h := sum_congr (s₁:=range d) rfl (fun i _ => test i)
  rw [sum_comm] at h
  simpa only [same,sum_const,card_range,smul_eq_mul] using h.symm

theorem stride_period (n s d : ℕ) (unit : Nat.Coprime 323 s) :
    (∀ j, reject (n+s*(j+d))=reject (n+s*j)) ↔ 323∣d := by
  constructor
  · intro rep
    apply (show Nat.Coprime 323 160 by decide).dvd_of_dvd_mul_right
    apply frequency (fun i => reject (n+s*i)) d 323 160 rep
    intro i
    simp only [mul_add,←add_assoc]
    exact every_ending (n+s*i) s unit
  rintro ⟨u,rfl⟩ j
  apply repeats323
  rw [mul_add,←add_assoc]
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
    (by rw [Nat.add_sub_cancel_left];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      |>.symm

def marks (n : ℕ) := fun i : ℕ => reject (n+i)

theorem marks_iff (x y : ℕ) : marks x = marks y ↔ x≡y [MOD 323] := by
  have forward (i j : ℕ) (le : i≤j) (same : marks i=marks j) : i≡j [MOD 323] := by
    rw [Nat.modEq_iff_dvd' le,←stride_period i 1 _ (by decide)]
    intro t
    simpa only [marks,one_mul,show i+(t+(j-i))=j+t by omega] using
      congrFun same.symm t
  constructor
  · intro e
    rcases le_total x y with h|h
    · exact forward x y h e
    exact (forward y x h e.symm).symm
  intro e
  funext i
  exact repeats323 (e.add_right i)

theorem all_one_view (n b j : ℕ) :
    Lift.Trace 16 (b+1) (n+2^(4+(b+1))*j) = Lift.Trace 16 (b+1) n := by
  rw [Lift.trace_iff 4 16 b _ _ (by decide) (by decide)]
  exact Nat.add_mul_mod_self_left _ _ _

end Window.FactorGap
