import Fixed

/- A plan and its reversal have the same counts. Choose the one
   with fewer descents in the cyclic order, counting one direction
   or the other for each adjacent pair. -/
namespace ReversePlan
open Counts Turns

variable {k : Nat}

def rev (s : Nat → Fin k) (n i : Nat) := s (n-1-i)

theorem allowed {s : Nat → Fin k} {n} (h : legal s n) : legal (rev s n) n := by
  intro t p
  unfold rev
  have q := h (n-1-(t+1)) (by omega)
  rw [show n-1-(t+1)+1=n-1-t by omega] at q
  exact q.symm

theorem shift (s : Nat → Fin k) (n : Nat) :
    (fun t => rev s (n+1) (t+1)) = rev s n := by
  funext i
  unfold rev
  rw [show n+1-1-(i+1)=n-1-i by omega]

theorem front (s : Nat → Fin k) (n : Nat) (a : Fin k) :
    uses s (n+1) a = uses (fun i => s (i+1)) n a + unit (s 0) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [uses] at ih ⊢
    omega

theorem same (s : Nat → Fin k) (n : Nat) : uses (rev s n) n = uses s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext a
    rw [front,shift,ih,uses]
    simp [rev]

def score (a : Fin k) := (a.val+1)%k

def fall (a b : Fin k) : Nat := if score a ≤ score b then 0 else 1

def drops (s : Nat → Fin k) : Nat → Nat
  | 0 => 0
  | t+1 => drops s t + fall (s t) (s (t+1))

theorem first (s : Nat → Fin k) (n : Nat) :
    drops s (n+1) = drops (fun i => s (i+1)) n + fall (s 0) (s 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [drops] at ih ⊢
    omega

theorem turn (s : Nat → Fin k) (n : Nat) :
    drops s n + drops (rev s (n+1)) n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [first (rev s (n+2)) n,shift,drops]
    have x : rev s (n+2) 0 = s (n+1) := by simp [rev]
    have y : rev s (n+2) 1 = s n := by simp [rev]
    rw [x,y]
    unfold fall
    split <;> split <;> omega

theorem cheaper {s : Nat → Fin k} {n} (h : legal s (n+1)) :
    ∃ w : Nat → Fin k, legal w (n+1) ∧ uses w (n+1) = uses s (n+1) ∧
      drops w n ≤ n/2 := by
  have l := turn s n
  by_cases e : drops s n ≤ n/2
  · exact ⟨s,h,rfl,e⟩
  exact ⟨rev s (n+1),allowed h,same _ _,by omega⟩

end ReversePlan
