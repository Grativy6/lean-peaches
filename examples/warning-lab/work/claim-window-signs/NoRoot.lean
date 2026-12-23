import ListEquation
noncomputable section
namespace Window.Signs
open Window.K Window.Warning Window.Inside Finset

/-- One square, optionally followed by a multiplication by X. -/
abbrev Job := Bool × Coefs × Coefs
abbrev Note := List Job × Coefs × Coefs

def nextWord (b : Bool) (u : Coefs) :=
  if b then 0::times u u else times u u

def nextPower (e : ℕ) (b : Bool) := 2*e+if b then 1 else 0

def walk (q : ℕ) (f v w : Coefs) : List Job → ℕ → Coefs → Bool
  | [],e,u =>
    e==q && same q (times u v) (plus (times f w) (1::v))
  | (b,t,r)::tail,e,u =>
    same q (nextWord b u) (plus (times f t) r) && walk q f v w tail (nextPower e b) r

def verifies (q k z : ℕ) (note : Note) := walk q (problem q k z) note.2.1 note.2.2 note.1 1 [0,1]

variable {q k z n : ℕ} {f v w : Coefs}

theorem update {x : ZMod q} {u : Coefs} {e : ℕ} (p : ev x u=x^e) (b : Bool) :
    ev x (nextWord b u) = x^(nextPower e b) := by
  cases b <;> simp only [nextWord,nextPower,Bool.false_eq_true,ite_false,ite_true,ev,
    Nat.cast_zero,zero_add,ev_mul,p,two_mul,pow_add,pow_zero,pow_one] <;> ring

theorem walk_sound (hp : q.Prime) (x : ZMod q) (root : ev x f=0) (steps : List Job)
    (e : ℕ) (u : Coefs) (p : ev x u=x^e) (pass : walk q f v w steps e u=true) : False := by
  let : Fact q.Prime := ⟨hp⟩
  induction steps generalizing e u with
  | nil =>
    rw [walk,Bool.and_eq_true,beq_iff_eq] at pass
    have test := ev_equal x pass.2
    rw [ev_mul,ev_plus,ev_mul,root,zero_mul,zero_add,ev,p,pass.1,ZMod.pow_card,Nat.cast_one] at test
    exact one_ne_zero (add_eq_right.mp test.symm)
  | cons step tail ih =>
    obtain ⟨b,t,r⟩ := step
    rw [walk,Bool.and_eq_true] at pass
    have test := ev_equal x pass.1
    rw [ev_plus,ev_mul,root,zero_mul,zero_add,update p] at test
    exact ih _ _ test.symm pass.2

theorem no_row (hp : q.Prime) (note : Note) (checked : verifies q k z note=true)
    (n : ℕ) : ¬ways n k ≡ z [MOD q] := by
  intro yes
  exact walk_sound hp _ (zero_at hp.pos yes) note.1 1 [0,1] (by simp [ev]) checked

end Window.Signs
