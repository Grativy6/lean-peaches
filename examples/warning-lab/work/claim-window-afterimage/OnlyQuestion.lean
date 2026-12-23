import ReturnBit
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {f : ℕ → Bool} {p : ℕ}

def repeats (f : ℕ → Bool) (p : ℕ) := ∀ b, f (b+p)=f b

theorem repeats.reduced (rep : repeats f p) (b : ℕ) :
    f b=f (b%p) := by
  have aux (r i : ℕ) : f (r+p*i)=f r := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ,←add_assoc,rep _,ih]
  exact (congrArg f (Nat.mod_add_div b p).symm).trans (aux (b%p) (b/p))

theorem no_shorter (w : works f) (pos : 0<p) (rp : repeats f p) : 4≤p := by
  obtain ⟨a,b,c,d⟩ := constraints w
  by_contra! bad
  rcases (show p=1 ∨ p=2 ∨ p=3 by omega) with rfl|rfl|rfl
  · exact a (rp 6).symm
  · exact d (rp 9).symm
  rw [rp.reduced 6,rp.reduced 7] at a
  rw [rp.reduced 8,rp.reduced 9] at b
  rw [rp.reduced 10,rp.reduced 11] at c
  change f 0≠f 1 at a
  change f 2≠f 0 at b
  change f 1≠f 2 at c
  clear rp d
  revert a b c
  generalize f 0=x;generalize f 1=y;generalize f 2=z
  cases x <;> cases y <;> cases z <;> decide

theorem question_repeats : repeats question 4 := by
  intro b
  unfold question
  rw [Nat.add_mod_right]

theorem palette : ∀ a b c d : Bool, c≠d → a≠b → b≠d → b=(!a) ∧ c=(!a) ∧ d=a := by
  decide

theorem four_iff (rp : repeats f 4) :
    works f ↔ f=question ∨ f=(fun b => !(question b)) := by
  constructor
  · intro w
    obtain ⟨a,b,_,d⟩ := constraints w
    rw [rp.reduced 6,rp.reduced 7] at a
    rw [rp.reduced 8,rp.reduced 9] at b
    rw [rp.reduced 9,rp.reduced 11] at d
    change f 2≠f 3 at a
    change f 0≠f 1 at b
    change f 1≠f 3 at d
    have small (x : ℕ) : f x = (if f 0 then !(question x) else question x) := by
      rw [rp.reduced x,question_repeats.reduced x]
      have lt := Nat.mod_lt x (by decide : 0<4)
      generalize x%4 = u at lt ⊢
      obtain ⟨e1,e2,e3⟩ := palette _ _ _ _ a b d
      interval_cases u <;> simp [e1,e2,e3,question]
    cases flag : f 0
    · left;funext x;simpa [flag] using small x
    · right;funext x;simpa [flag] using small x
  rintro (rfl|rfl)
  · exact one_bit
  intro k hk
  obtain ⟨read,R⟩ := one_bit k hk
  exact ⟨fun n bit j => read n (!bit) j,fun b j => by simp [R]⟩

theorem two_digits (b : ℕ) :
    question b=true ↔ b%2≠b/2%2 := by
  rw [question,decide_eq_true_eq]
  omega

theorem bare_count_fails :
    ¬∃ read : ℕ → ℕ, ∀ b, read (seen 46 b)=seen 46 (b+1) := by
  rintro ⟨read,h⟩
  have x := h 9
  have y := h 11
  change read (seen 46 9)=seen 46 10 at x
  change read (seen 46 11)=seen 46 12 at y
  rw [collision46.1,collision46.2.2.1] at x
  rw [collision46.2.1,collision46.2.2.2] at y
  omega

end Window.Spill
