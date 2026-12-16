import DistanceFour

namespace Mixed
open ExactCut Seven MissingReply

variable {m g h e f : ℕ} {xs ys : List ℕ}

theorem join (a : distance m g xs) (b : distance m h ys) :
    distance m (g+h) (xs++ys) := by
  intro i j r t hr ht ne
  rw [add_count]
  exact Nat.add_le_add (a i j r t hr ht ne) (b i j r t hr ht ne)

theorem repeat_distance (a : distance m g xs) (n : ℕ) : distance m (g*n) (times xs n) := by
  induction n with
  | zero =>
    intro i j r t _ _ _
    rw [Nat.mul_zero]
    exact Nat.zero_le _
  | succ n ih =>
    rw [times,Nat.mul_succ]
    exact join ih a

theorem length_times (xs : List ℕ) (n : ℕ) : (times xs n).length = xs.length*n := by
  induction n with
  | zero => simp [times]
  | succ n ih => rw [times,Nat.mul_succ,List.length_append,ih]

theorem count_times (x : ℕ) (xs : List ℕ) (n : ℕ) :
    (times xs n).count x = xs.count x*n := by
  induction n with
  | zero => simp [times]
  | succ n ih => rw [times,Nat.mul_succ,List.count_append,ih]

def schedule (m g : ℕ) := times (relay m) (g/4) ++ times (ordinary m) (g%4)
def quarterCount (m : ℕ) (xs : List ℕ) := xs.count m + xs.count (3*m+1)

theorem constructed (hm : 5 ≤ m) (e f : ℕ) :
    solves m (m+1) (schedule m (gap e f)) e f := by
  have base : distance m 1 (ordinary m) :=
    (distance_iff (e:=0) (f:=0)).mp (sufficient (by omega) (ordinary_shape (by omega : 3 ≤ m)).rule)
  apply distance_iff.mpr
  have proof := join (repeat_distance (distance_four hm) (gap e f/4))
    (repeat_distance base (gap e f%4))
  rwa [show 4*(gap e f/4)+1*(gap e f%4) = gap e f by omega] at proof

theorem realized_price (hm : 5 ≤ m) (g : ℕ) :
    (schedule m g).length = 4*g ∧ quarterCount m (schedule m g) = 2*g-g/4 := by
  have a : (relay m).count m = 3 ∧ (relay m).count (3*m+1) = 4 := by
    simp (disch := omega) [relay,rails,rest]
  have b := ordinary_shape (by omega : 3 ≤ m)
  unfold quarterCount schedule
  rw [List.length_append,length_times,length_times,List.count_append,List.count_append,
      count_times,count_times,count_times,count_times,a.1,a.2,b.leftQ,b.rightQ]
  change 16*(g/4)+4*(g%4) = _ ∧ 3*(g/4)+1*(g%4)+(4*(g/4)+1*(g%4)) = _
  omega

/-- Among all shortest fixed schedules, how many questions must address
one of the two quarter gaps? The total length is already sharp by minimum. -/
theorem best (hm : 5 ≤ m) (e f : ℕ) :
    IsLeast {k | ∃ xs, solves m (m+1) xs e f ∧ xs.length = 4*gap e f ∧
      quarterCount m xs = k} (2*gap e f-gap e f/4) := by
  refine ⟨⟨_,constructed hm e f,realized_price hm (gap e f)⟩,?_⟩
  rintro _ ⟨xs,ok,len,rfl⟩
  have h := discount hm ok (tight (by omega) ok len)
  unfold quarterCount
  omega

theorem first_break :
    solves 16 17 (relay 16) 1 1 ∧ (relay 16).length = 16 ∧
      (relay 16).count 16 = 3 ∧ (relay 16).count 49 = 4 :=
  ⟨distance_iff.mpr (distance_four (by decide)),by decide⟩
end Mixed
