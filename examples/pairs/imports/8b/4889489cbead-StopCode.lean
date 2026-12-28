import WalkPrice

/- Different stopped searches may overshoot by different amounts.
   Use one result code z+1 while preserving the first raw landing. -/
namespace StopCode
open Window.K Window.Warning Window.Binary WalkPrice

def code (k u z t : Nat) := min (z+1) (bounded k u z t)
def update (k z x : Nat) := if x ≤ z then min (z+1) (jump k x) else z+1
def flat (k u z t : Nat) := code k u z t = code k u z (t+1)
def stops (k u z t : Nat) := flat k u z t ∧ ∀ i, i<t → ¬flat k u z i

theorem next (k u z t : Nat) : code k u z (t+1) = update k z (code k u z t) := by
  unfold code update
  rw [bounded]
  dsimp only
  split
  · rw [Nat.min_eq_right (show bounded k u z t ≤ z+1 by omega),ite_eq_left (by assumption)]
  · rw [Nat.min_eq_left (show z+1 ≤ bounded k u z t by omega),ite_eq_right (by omega)]

theorem stays {k u z t : Nat} (h : flat k u z t) : flat k u z (t+1) := by
  unfold flat at *
  rw [next k u z (t+1),← h,← next]
  exact h

theorem cap {k u : Nat} (p : 0<k) (l : k<u) (z t : Nat) :
    code k u z t = min (z+1) (walk k u t) := by
  have h := bound_spec p l z t
  unfold code
  omega

theorem order {k u v : Nat} (p : 0<k) (l : k<u) (a : u ≤ v)
    (b : v ≤ jump k u) (z t : Nat) :
    code k u z t ≤ code k v z t ∧ code k v z t ≤ code k u z (t+1) := by
  rw [cap p l,cap p (Nat.lt_of_lt_of_le l a),cap p l]
  have h := between p l a b t
  omega

theorem done {k u : Nat} (p : 0<k) (l : k<u) (z : Nat) : flat k u z (budget k u z) := by
  unfold flat code
  rw [bounded]
  change min _ (answer k u z) = min _
    (if answer k u z ≤ z then jump k (answer k u z) else answer k u z)
  split
  · rename_i inside
    have s := access p l inside
    rw [(fixed_iff _ _ p (Nat.lt_of_lt_of_le l s.1)).mpr s.2.1]
  · rfl

theorem difference {k u v z t r : Nat} (p : 0<k) (l : k<u) (a : u ≤ v)
    (b : v ≤ jump k u) (h : stops k u z t) (e : stops k v z r) :
    r ≤ t ∧ t ≤ r+1 := by
  constructor
  · apply Nat.le_of_not_gt
    intro lt
    apply e.2 t lt
    have x := h.1
    have y := stays x
    have p0 := order p l a b z t
    have p1 := order p l a b z (t+1)
    unfold flat at x y ⊢
    omega
  · apply Nat.le_of_not_gt
    intro lt
    apply h.2 (r+1) lt
    have x := e.1
    have y := stays x
    have p0 := order p l a b z r
    have p1 := order p l a b z (r+1)
    have p2 := order p l a b z (r+1+1)
    unfold flat at x y ⊢
    omega

end StopCode
