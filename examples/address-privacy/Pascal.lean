import PacketCost

/- A finite sum over words, newest letter first. No enumeration of
   17^16 words is needed. Each branch fixes a single earlier symbol. -/
namespace Pascal
open Events Counts
variable {k : Nat}

def tally : Nat → (List (Fin k) → Nat) → Nat
  | 0,f => f []
  | n+1,f => total (fun a => tally n (fun w => f (a::w)))

theorem all (k n c : Nat) : tally (k:=k) n (fun _ => c) = k^n*c := by
  induction n with
  | zero => simp [tally]
  | succ n ih => simp only [tally,ih,constant,Nat.pow_succ];rw [Nat.mul_comm _ k,Nat.mul_assoc]

theorem ext {n} {f g : List (Fin k) → Nat} (h : ∀ w, w.length=n → f w=g w) :
    tally n f=tally n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [tally,tally]
    apply congrArg total
    funext a
    exact ih (fun w l => h (a::w) (by simp [l]))

theorem split_at (a : Fin k) (f : Fin k → Nat) {x y : Nat} (same : f a=x)
    (other : ∀ b, b≠a → f b=y) :
    total f = x+(k-1)*y := by
  have e : (fun i => f i + one a y i) = fun i => y+one a x i := by
    funext i
    by_cases eq : i=a
    · subst i
      simp [one,same,Nat.add_comm]
    simp [one,eq,other i eq]
  have v := congrArg total e
  rw [plus,plus,weight,constant,weight] at v
  have p : (k-1).succ=k := by have := a.isLt;omega
  have h := Nat.succ_mul (k-1) y
  rw [p] at h
  omega

def choose : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | n+1,i+1 => choose n (i+1) + choose n i

def flips (a : Fin k) (n f : Nat) :=
  tally n fun w => if Events.changes a w=f then 1 else 0

theorem fixed (a : Fin k) (n : Nat) : flips a n 0=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [flips,tally]
    apply (split_at a _ (x:=1) (y:=0) ?_ ?_).trans (by simp)
    · simpa [Events.changes,flips] using ih
    intro b e
    simp [Events.changes,Ne.symm e,all]

theorem next (a : Fin k) (n f : Nat) : flips a n f = choose n f * (k-1)^f := by
  induction n generalizing a f with
  | zero =>
    cases f with
    | zero => rfl
    | succ i => simp [flips,tally,Events.changes,choose]
  | succ n ih =>
    cases f with
    | zero => simp [fixed,choose]
    | succ f =>
      rw [flips,tally]
      refine (split_at a _ (x:=choose n (f+1)*(k-1)^(f+1)) (y:=choose n f*(k-1)^f) ?_ ?_).trans ?_
      · simpa [Events.changes,flips] using ih a (f+1)
      · intro b e
        simpa [Events.changes,Ne.symm e,flips] using ih b f
      rw [choose,Nat.add_mul,Nat.pow_succ,Nat.mul_comm (k-1) (choose n f*(k-1)^f),
        Nat.mul_assoc (choose n f)]

end Pascal
