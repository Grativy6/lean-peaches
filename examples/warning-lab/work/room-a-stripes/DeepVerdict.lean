import DeepRoutes

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Density Frequency Moments Reflection Finset

variable {a n p d m N k l x y z q i j u v e t g w : ℕ}

inductive Verdict where
  | lost
  | divided
  | pending
  deriving DecidableEq

/-- Follow a retained pair for at most t further splits. -/
def watch (k a d : ℕ) : (m y t : ℕ) → Verdict
  | _,_,0 => .pending
  | m,y,t+1 =>
    let next := pairAt k a d m y
    if next=(3,1) then watch k a d (m+1) y t
    else if next=(1,3) then watch k a d (m+1) (y+2^m) t
    else if next=(1,1) then .lost else .divided

theorem Live.left (b : Live k a n p d m y) (eq : pairAt k a d m y=(3,1)) :
    Live k a n p d (m+1) y :=
  ⟨b.root,b.odd,by rw [pow_succ];have := b.bound;omega,congrArg Prod.fst eq⟩

theorem Live.right (b : Live k a n p d m y) (eq : pairAt k a d m y=(1,3)) :
    Live k a n p d (m+1) (y+2^m) :=
  ⟨b.root,odd_right b.odd b.pos,by rw [pow_succ];have := b.bound;omega,congrArg Prod.snd eq⟩

theorem Live.missing (b : Live k a n p d m y) (hit : watch k a d m y t=.lost) :
    (Window.Roots.places k).card+2 ≤ k := by
  induction t generalizing m y with
  | zero => contradiction
  | succ t ih =>
    rw [watch] at hit
    simp only at hit
    split at hit
    · rename_i left
      exact ih (b.left left) hit
    split at hit
    · rename_i right
      exact ih (b.right right) hit
    split at hit
    · rename_i gone
      have cost := b.balance
      have left := congrArg Prod.fst gone
      have right := congrArg Prod.snd gone
      simp only [pairAt] at left right
      have paid : costAtNode k a d m y=2 := by omega
      rw [costAtNode,cleared_loss] at paid
      exact places_of_gap (paid ▸ loss_le (segment k k) (address b.root.seed.1 b.bound))
    contradiction

theorem Live.agree (b : Live x a n p d m y) (r : Reach d p (m+t) N)
    (same : k%2^(widthAt d (m+t))=x%2^(widthAt d (m+t))) :
    watch k a d m y t=watch x a d m y t := by
  induction t generalizing m y with
  | zero => rfl
  | succ t ih =>
    have here := r.earlier (by omega : m ≤ m+(t+1))
    have step := r.earlier (by omega : m+1 ≤ m+(t+1))
    have le : widthAt d (m+1) ≤ widthAt d (m+(t+1)) := by unfold widthAt;omega
    have both := (b.band here).pair step (trim le same)
    rw [show m+(t+1)=m+1+t by omega] at same r
    rw [watch,watch]
    simp only [both]
    split
    · rename_i left
      exact ih (b.left left) r same
    split
    · rename_i right
      exact ih (b.right right) r same
    rfl

/-- A failed path is inherited by the entire input word. -/
theorem whole_word (b : Live x a n p d m y) (r : Reach d p (m+t) N)
    (hit : watch x a d m y t=.lost) (same : k%2^(widthAt d (m+t))=x%2^(widthAt d (m+t))) :
    (Window.Roots.places k).card+2 ≤ k := by
  have start := b.band (r.earlier (Nat.le_add_right _ _))
  have low := trim (by unfold widthAt;omega : widthAt d m ≤ widthAt d (m+t)) same
  exact (start k low).missing ((b.agree r same).trans hit)

end Stripes.Deep
