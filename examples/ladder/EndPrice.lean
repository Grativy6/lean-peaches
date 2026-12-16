import AllDistances

namespace Ladder
open Mixed ExactCut MissingReply

def endCount (m : ℕ) (xs : List ℕ) := xs.count 1 + xs.count (4*m)
def segment (a n x : ℕ) := a ≤ x ∧ x < a+2*n

theorem interval (a n d : ℕ) (xs : List ℕ)
    (pairs : ∀ i, i < n → d ≤ xs.count (a+2*i) + xs.count (a+2*i+1)) :
    n*d ≤ charge (segment a n) xs := by
  induction n with
  | zero => simp
  | succ n ih =>
    have before := ih (fun i lt => pairs i (by omega))
    have last := pairs n (by omega)
    have inc : charge (fun x => x=a+2*n ∨ x=a+2*n+1 ∨ segment a n x) xs ≤
        charge (segment a (n+1)) xs := by
      apply mono
      unfold segment;intros;omega
    rw [split_count,split_count] at inc <;> try (unfold segment;omega)
    rw [Nat.succ_mul]
    omega

variable {m n g : ℕ} {xs : List ℕ}

theorem paired (hm : 4 ≤ m) (even : m=2*n+2) (c : Checks m g xs) :
    (m-2)*(g-endCount m xs) ≤ charge (low m) xs + charge (high m) xs := by
  let d := g-endCount m xs
  have p : n*d ≤ charge (low m) xs := by
    have inc : charge (segment (m+2) n) xs ≤ charge (low m) xs := by
      apply mono
      unfold low segment;intros;omega
    apply le_trans _ inc
    apply interval
    intro i lt
    have h := (c.grid (m+2+2*i) (by omega) (by omega)).1
    unfold edge at h
    unfold d endCount;omega
  have q : n*d ≤ charge (high m) xs := by
    have inc : charge (segment (2*m+2) n) xs ≤ charge (high m) xs := by
      apply mono
      unfold high segment;intros;omega
    apply le_trans _ inc
    apply interval
    intro i lt
    have h := (c.grid (m+1+2*i) (by omega) (by omega)).2.1
    unfold edge at h
    rw [show m+1+2*i+m+1 = 2*m+2+2*i by omega,
      show m+1+2*i+m+2 = 2*m+2+2*i+1 by omega] at h
    unfold d endCount;omega
  rw [show m-2=n+n by omega,Nat.add_mul]
  exact Nat.add_le_add p q

theorem shortfall (hm : 4 ≤ m) (even : m=2*n+2) (c : Checks m g xs) :
    (2*m-5)*(g-endCount m xs) ≤ g := by
  have double := paired hm even c
  have a := c.groups.ll
  have b := c.groups.rr
  have p := c.left
  have q := c.right
  rw [show 2*m-5 = 2*(m-2)-1 by omega,Nat.sub_mul,Nat.mul_assoc,one_mul]
  unfold endCount at *
  omega

theorem lower (hm : 4 ≤ m) (even : m=2*n+2) (c : Checks m g xs) :
    g-g/(2*m-5) ≤ endCount m xs := by
  have h := shortfall hm even c
  rw [Nat.mul_comm] at h
  have := (Nat.le_div_iff_mul_le (by omega : 0 < 2*m-5)).mpr h
  omega
end Ladder
