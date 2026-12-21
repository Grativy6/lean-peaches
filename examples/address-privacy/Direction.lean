import Threshold

/- On the periodic track we can measure the exact price of one
   prescribed plan. The greedy construction also gives a lower bound. -/
namespace Direction
open Blocks Shared Rotation
variable {k n N : Nat}

def accepts (pos : 0<k) (s : Nat → Fin k) (n N : Nat) :=
  ∃ B : Layout k n, reads (periodic pos) B ∧ (∀ t, t<n → B.edge t=s t) ∧
    ∀ t, t≤n → ∀ a, B.site t a < N

theorem earliest {s : Nat → Fin k} {B : Layout k n} {pos : 0<k}
    (h : reads (periodic pos) B) (e : ∀ t, t<n → B.edge t=s t)
    {t} (l : t≤n) (a) : start s t ≤ B.site t a := by
  induction t generalizing a with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have min := Gap.height B (t:=t) (by omega) (lo:=start s t)
      (fun i => ih (by omega) i)
    have tag : periodic pos (B.site t (B.edge t)) = s t := (h _ (by omega) _).trans (e t (by omega))
    rw [start]
    exact Nat.le_trans (nearest pos (by omega) tag) (B.bottom _ (by omega) _)

theorem price_of (pos : 0<k) {s : Nat → Fin k} (p : Turns.legal s n) (N) :
    accepts pos s n N ↔ start s n+k ≤ N := by
  constructor
  · rintro ⟨B,r,e,u⟩
    exact Fixed.last_block (B:=B) pos (earliest r e (Nat.le_refl _)) (u _ (Nat.le_refl _))
  intro l
  let B := layout pos p
  have last : ∀ a, B.site n a<N := by
    intro a
    change slot s n n a<N
    rw [slot,ite_eq_right (by omega)]
    have v := (interval (start s n) a).2
    omega
  refine ⟨B,fun i _ => label pos s n i,fun _ _ => rfl,?_⟩
  intro t h a
  by_cases eq : t=n
  · subst t
    exact last a
  exact Nat.lt_of_le_of_lt (crosses B (by omega) (Nat.le_refl _) a a) (last a)

def descending (t : Nat) : Fin 17 := ⟨(32-2*t)%17,Nat.mod_lt _ (by decide)⟩

theorem allowed : Turns.legal descending 16 := by
  intro i h e
  have := congrArg Fin.val e
  simp only [descending] at this
  omega

theorem long : start descending 16 = 512 := by decide

theorem short : start (ReversePlan.rev descending 16) 16 = 304 := by decide

theorem flip (N : Nat) :
    Turns.uses descending 16 = Turns.uses (ReversePlan.rev descending 16) 16 ∧
    (accepts (by decide) descending 16 N ↔ 529≤N) ∧
    (accepts (by decide) (ReversePlan.rev descending 16) 16 N ↔ 321≤N) := by
  rw [price_of _ allowed,price_of _ (ReversePlan.allowed allowed),long,short]
  exact ⟨(ReversePlan.same _ _).symm,Iff.rfl,Iff.rfl⟩

end Direction
