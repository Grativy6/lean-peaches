import Different

namespace OneTurn

def steady (b c : Nat) (P R G : Nat → Nat) :=
  P b≤c ∧ ∀ i, b ≤ i → 1≤R i ∧ G i+P (i+1)+R i=P i+1

def profile (b c t : Nat) (P R G : Nat → Nat) := ∀ i, b ≤ i →
  P i=(if i≤t then c else 0) ∧ R i=(if i=t then c+1 else 1) ∧ G i=0

variable {b c t i j : Nat} {P R G : Nat → Nat}

theorem nonincreasing (q : steady b c P R G) (first : b ≤ i) (h : i≤j) :
    P j≤P i := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k le ih =>
    have := q.2 k (first.trans le)
    omega

theorem once (q : steady b c P R G) (time : b≤t) :
    R t=c+1 ↔ profile b c t P R G := by
  constructor
  · intro full i h
    have iCap := (nonincreasing q le_rfl h).trans q.1
    have tCap := (nonincreasing q le_rfl time).trans q.1
    have active := q.2 t time
    have pay := q.2 i h
    rcases lt_trichotomy i t with lt|eq|lt
    · have := nonincreasing q (by omega : b ≤ i+1) lt
      split_ifs <;> omega
    · subst i
      split_ifs <;> omega
    · have := nonincreasing q (by omega : b≤t+1) lt
      split_ifs <;> omega
  · intro table
    simpa using (table t time).2.1

open Stripes Stripes.Run Stripes.Density Window.Settling
def schedule (x : Nat) := profile 4 2 7 (fun d => symbol x 10 d)
    (fun d => Fold.right 10 d x) (fun d => Fold.lossAt 10 d x)

theorem balance (x : Nat) : steady 4 2 (fun d => symbol x 10 d)
    (fun d => Fold.right 10 d x) (fun d => Fold.lossAt 10 d x) := by
  have g : Shape 10 4 3 := by constructor <;> decide
  refine ⟨g.cap (by decide) _,?_⟩
  intro d h
  have fits : 10<2^d := lt_of_lt_of_le (by decide : 10<2^4) (Nat.pow_le_pow_right (by decide) h)
  exact ⟨Frequency.positive_right fits h x,Flow.balance x fits⟩

theorem ends (x : Nat) : schedule x ↔ x%128=78 ∨ x%128=59 := by
  have c := once (balance x) (by decide : 4≤7)
  apply c.symm.trans
  unfold Fold.right
  by_cases h : x%2=0
  · rw [(ten_even h).2.1]
    omega
  · rw [(ten_odd (by omega : x%2=1)).2.1]
    omega

theorem full (x y a b : Nat) (p : Fold.code a 0 x) (q : Fold.code b 1 y) :
    schedule x ∧ schedule y := by
  obtain ⟨l,r⟩ := Different.codes p q (by decide : 4≤7)
  exact ⟨(once (balance x) (by decide : 4≤7)).mp (l.2.2.mpr rfl),
    (once (balance y) (by decide : 4≤7)).mp (r.2.2.mpr rfl)⟩

end OneTurn
