import SpecialCensus
namespace Window.Nineteen
open Window.Growing Window.K

/-- d extra digits after the leading two. -/
def period (d : ℕ) := 18*19^(d+1)
def Quiet (d b : ℕ) := b%342=5 ∧ reaches d (view (phase (b/342)))
def regularDigit (i : ℕ) := i≠17 ∧ i≠5

noncomputable def survivors (d : ℕ) := tally (period d) (Attainable 16 (19^(d+2)))

theorem from_phase {b : ℕ} (h : b%342=5) : phase (b/342)=b := by unfold phase;omega

theorem split (d b : ℕ) :
    Attainable 16 (19^(d+2)) b ↔ regularDigit (b%18) ∨ Quiet d b := by
  rw [exact_screen]
  by_cases h : b%342=5
  · have lo : b%18=5 := by omega
    simp [regularDigit,Quiet,h,from_phase h,lo]
  · simp [regularDigit,Quiet,h]

theorem period_exact (d x y : ℕ) :
    2^x ≡ 2^y [MOD 19^(d+2)] ↔ x ≡ y [MOD period d] :=
  cycle_exact (d+1) _ _

theorem repeats (d b : ℕ) :
    Attainable 16 (19^(d+2)) b ↔ Attainable 16 (19^(d+2)) (b % period d) :=
  periodic_exponents ((period_exact d _ _).mpr (Nat.mod_modEq _ _).symm)

theorem ordinary_count : tally 18 regularDigit=16 := by
  have h : group 18 regularDigit = (Finset.range 17).erase 5 := by
    ext i
    simp only [item,regularDigit,Finset.mem_erase,Finset.mem_range]
    omega
  rw [tally,h]
  decide +kernel

theorem branch_count (d : ℕ) : tally (period d) (Quiet d)=sqCount d := by
  have e : period d=342*19^d := by rw [period,pow_succ',←Nat.mul_assoc]
  rw [e]
  exact (one_tile 342 (19^d) 5 (by decide)
    (fun j => reaches d (view (phase j)))).trans (phase_count d)

theorem total (d : ℕ) : survivors d=16*19^(d+1)+sqCount d := by
  have sep : ∀ b, regularDigit (b%18) → ¬Quiet d b := by
    intro b r q
    have := q.1
    have := r.2
    omega
  have count : tally (period d) (fun x => regularDigit (x%18))=16*19^(d+1) :=
    (by_digit 18 (19^(d+1)) (by decide) regularDigit).trans (by rw [ordinary_count])
  rw [survivors,same_tally (Q:=fun b => regularDigit (b%18) ∨ Quiet d b)
    (fun b _ => split d b),separate _ _ _ sep,count,branch_count]

theorem exact_count (d : ℕ) :
    40*survivors d=641*19^(d+1)+(if d%2=0 then 21 else 39) := by
  have := squares_exact d
  rw [total]
  omega

theorem floor_law (d : ℕ) :
    period d-survivors d=79*period d/720 := by
  have e := exact_count d
  unfold period
  split at e <;> omega

theorem unique_drop (d : ℕ) :
    survivors d*19-survivors (d+1) = if d%2=0 then 9 else 18 := by
  have a := exact_count d
  have b := exact_count (d+1)
  rw [pow_succ _ (d+1)] at b
  split_ifs at * <;> omega

theorem nonempty_cut (d : ℕ) :
    survivors (d+1)<19*survivors d := by
  have e := unique_drop d
  split at e <;> omega

theorem earned19 {b n : ℕ} (hit : ways n 16=2^b) (d : ℕ) :
    regularDigit (b%18) ∨ Quiet d b :=
  (split d b).mp ⟨n,by rw [hit]⟩

end Window.Nineteen
