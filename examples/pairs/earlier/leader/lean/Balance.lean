import Price
namespace TwoDesks

/-- Supply w different names behind each of m labels, before seeing votes. -/
def roomFor (N m w : Nat) (c : Code) :=
  ∃ g : Nat → Nat → Nat, (∀ u < m, ∀ x < w, g u x < N ∧ c (g u x) = u) ∧
    ∀ u < m, ∀ x < w, ∀ y < w, g u x = g u y → x = y

def privateVote (N k t m w : Nat) :=
  ∃ c, small N m c ∧ vote N k t c ∧ roomFor N m w c
def even (N m i : Nat) := i*m/N
def start (N m u : Nat) := (u*N + (m-1))/m

variable {N m h k t w : Nat} {c : Code}
theorem fit_even (n : 0 < N) (p : 0 < m) : small N m (even N m) := by
  intro i b
  apply (Nat.div_lt_iff_lt_mul n).mpr
  rw [Nat.mul_comm m]
  exact Nat.mul_lt_mul_of_pos_right b p

theorem tight_even (budget : N ≤ m * width N h) : tight N h (even N m) := by
  intro i j l r e
  have n : 0 < N := by omega
  have bound := BlindReview.same_bucket n (x := i*m) (y := j*m) e
  have near : j < i + width N h := by
    apply Nat.lt_of_mul_lt_mul_right (a := m)
    rw [Nat.add_mul,Nat.mul_comm (width N h)]
    omega
  unfold width at near
  split at near <;> omega

theorem start_here (p : 0 < m) (area : m*w ≤ N)
    {u x : Nat} (low : u < m) (l : x < w) :
    start N m u + x < N ∧ even N m (start N m u + x) = u := by
  have a := Nat.div_mul_le_self (u*N+(m-1)) m
  have b := Nat.lt_div_mul_add (a := u*N+(m-1)) p
  have d := Nat.mul_le_mul_right m l
  rw [Nat.succ_mul,Nat.mul_comm w] at d
  have g := Nat.mul_le_mul_right N low
  rw [Nat.succ_mul,Nat.mul_comm m N] at g
  unfold start even
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := m)
    rw [Nat.add_mul]
    omega
  · apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul];omega
    · rw [Nat.add_mul,Nat.succ_mul];omega

theorem room_even (p : 0 < m) (area : m*w ≤ N) :
    roomFor N m w (even N m) := by
  exact ⟨fun u x => start N m u + x,fun _ a _ b => start_here p area a b,
         fun _ _ _ _ _ _ => Nat.add_left_cancel⟩

theorem area (p : 0 < m) (l : 0 < w) (seats : roomFor N m w c) : m*w ≤ N := by
  obtain ⟨g,member,distinct⟩ := seats
  have group (i : Fin (m*w)) : i.val/w < m := (Nat.div_lt_iff_lt_mul l).mpr i.isLt
  have pos (i : Fin (m*w)) : i.val%w < w := Nat.mod_lt _ l
  let name (i : Fin (m*w)) : Fin N := ⟨_,(member _ (group i) _ (pos i)).1⟩
  have one : BlindReview.Spaced (m*w) name := by
    intro i j before same
    have h : g (i.val/w) (i.val%w) = g (j.val/w) (j.val%w) := congrArg Fin.val same
    have tag := (member _ (group i) _ (pos i)).2
    rw [h,(member _ (group j) _ (pos j)).2] at tag
    rw [tag] at h
    have rem := distinct _ (group i) _ (pos i) _ (pos j) h
    have eq := Nat.div_add_mod j.val w
    rw [tag,← rem,Nat.div_add_mod] at eq
    omega
  have q := Nat.mul_pos p l
  have u := BlindReview.lower_bound q (Nat.le_refl _) name one
  rwa [Nat.div_self q,Nat.mul_one] at u

theorem privacy_iff (room : k+t < N) (pos : 0 < k) (p : 0 < m) (l : 0 < w) :
    privateVote N k t m w ↔ N ≤ m * width N (N-(k+t)) ∧ m*w ≤ N := by
  constructor
  · rintro ⟨c,s,g,pr⟩
    exact ⟨(vote_price room pos).mp ⟨c,s,g⟩,area p l pr⟩
  · rintro ⟨a,b⟩
    exact ⟨even N m,fit_even (by omega) p,(vote_iff room pos).mpr (tight_even a),
      room_even p b⟩
end TwoDesks
