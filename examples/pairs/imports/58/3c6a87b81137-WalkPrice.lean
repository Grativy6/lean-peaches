import AnyJump

/- Room A. Moving the starting row and bounding the number of jumps.
   No uniqueness or finiteness assumption about later hits is needed. -/
namespace WalkPrice
open Window.K Window.Warning Window.Binary

def size (u k : Nat) := width (ways u k)
def needed (k u n : Nat) := 2^(size u k) ∣ ways n k
def found (k u z : Nat) := ∃ n, u ≤ n ∧ n ≤ z ∧ Extra n k
def visits (k u t n : Nat) := walk k u t=n ∧ ∀ i, i<t → walk k u i≠n
def budget (k u z : Nat) := (size z k-size u k)/2+1

theorem inside (k u v : Nat) (l : u ≤ v) : size u k ≤ size v k := by
  exact (width_iff _ _).mpr (Nat.le_trans (ways_mono_runs k u v l)
    ((width_iff _ _).mp (Nat.le_refl _)))

theorem right_bound {k u : Nat} (p : 0<k) (l : k<u) : jump k u < u+span k (size u k) := by
  have b := (jump_spec k u p l).2.1
  rw [targetBits,along_exact] at b
  exact b

theorem monotone {k u v : Nat} (p : 0<k) (l : k<u) (a : u ≤ v) : jump k u ≤ jump k v := by
  have h := jump_spec k v p (Nat.lt_of_lt_of_le l a)
  exact (jump_spec k u p l).2.2.2 _ (Nat.le_trans a h.1)
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 (inside k u v a)) h.2.2.1)

theorem same {k u v : Nat} (p : 0<k) (l : k<u) (a : u ≤ v) :
    jump k v = jump k u ↔ v ≤ jump k u ∧ needed k v (jump k u) := by
  have h := jump_spec k v p (Nat.lt_of_lt_of_le l a)
  constructor
  · intro eq
    rw [← eq]
    exact ⟨h.1,h.2.2.1⟩
  · rintro ⟨lo,d⟩
    exact Nat.le_antisymm (h.2.2.2 _ lo d) (monotone p l a)

theorem walks {k u v : Nat} (p : 0<k) (l : k<u) (a : u ≤ v) (t : Nat) :
    walk k u t ≤ walk k v t := by
  induction t with
  | zero => exact a
  | succ t ih =>
    exact monotone p (Nat.lt_of_lt_of_le l (walk_progress k u t p l).1) ih

theorem restart (k u t : Nat) : walk k (jump k u) t = walk k u (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (jump k) ih

theorem between {k u v : Nat} (p : 0<k) (l : k<u) (a : u ≤ v) (b : v ≤ jump k u) (t : Nat) :
    walk k u t ≤ walk k v t ∧ walk k v t ≤ walk k u (t+1) := by
  rw [← restart]
  exact ⟨walks p l a t,walks p (Nat.lt_of_lt_of_le l a) b t⟩

theorem past {k u : Nat} (p : 0<k) (l : k<u) (i t : Nat) (a : i ≤ t) :
    walk k u i ≤ walk k u t := by
  induction t with
  | zero => have : i=0 := by omega
            exact this ▸ Nat.le_refl _
  | succ t ih =>
    by_cases last : i=t+1
    · rw [last]; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (jump_spec k _ p
      (Nat.lt_of_lt_of_le l (walk_progress k u t p l).1)).1

theorem arrival {k u v t r n : Nat} (p : 0<k) (l : k<u) (a : u ≤ v) (b : v ≤ jump k u)
    (h : visits k u t n) (g : visits k v r n) : r ≤ t ∧ t ≤ r+1 := by
  have h1 := h.1
  have g1 := g.1
  have u1 := (between p l a b t).1
  have v1 := (between p l a b r).2
  constructor
  · apply Nat.le_of_not_gt
    intro lt
    have q := past p (Nat.lt_of_lt_of_le l a) t r (by omega)
    exact g.2 t lt (by omega)
  · apply Nat.le_of_not_gt
    intro lt
    have q := past p l (r+1) t (by omega)
    exact h.2 (r+1) lt (by omega)

theorem two_bits {k u : Nat} (p : 0 < k) (l : k < u) (miss : ¬ Extra (jump k u) k) :
    size u k + 2 ≤ size (jump k u) k := by
  have j := jump_spec k u p l
  have positiveCount := positive (jump k u) k
  let d := size u k
  have dpos := Nat.two_pow_pos d
  obtain ⟨q,e⟩ := j.2.2.1
  change ways (jump k u) k = 2^d*q at e
  have big : 3 ≤ q := by
    by_cases a : q=0
    · rw [a,Nat.mul_zero] at e
      omega
    by_cases b : q=1
    · exact False.elim (miss ((power_iff _ _).mpr
        ⟨Nat.lt_of_lt_of_le l j.1,d,by rw [e,b,Nat.mul_one]⟩))
    by_cases c : q=2
    · exact False.elim (miss ((power_iff _ _).mpr
        ⟨Nat.lt_of_lt_of_le l j.1,d+1,by rw [e,c,Nat.pow_succ]⟩))
    omega
  have lo := Nat.mul_le_mul_left (2^d) big
  rw [← e] at lo
  have notTwo : ¬ size (jump k u) k ≤ d+1 := by
    intro low
    have hi := (width_iff _ _).mp low
    rw [Nat.pow_succ] at hi
    omega
  change d+2 ≤ _
  omega

theorem climb {k u : Nat} (p : 0<k) (l : k<u) (t : Nat) (miss : ¬ Extra (walk k u t) k) :
    size u k + 2*t ≤ size (walk k u t) k := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    have above := Nat.lt_of_lt_of_le l (walk_progress k u t p l).1
    rw [walk] at miss ⊢
    have h := two_bits p above miss
    have prior : ¬ Extra (walk k u t) k := by
      intro e
      apply miss
      rwa [(fixed_iff _ _ p above).mpr e]
    specialize ih prior
    omega

theorem no_overshoot {k u n : Nat} (p : 0<k) (l : k<u) (a : u ≤ n)
    (h : Extra n k) (t : Nat) : walk k u t ≤ n := by
  induction t with
  | zero => exact a
  | succ t ih =>
    exact no_skip k _ n p (Nat.lt_of_lt_of_le l (walk_progress k u t p l).1) ih h

-- The clipped search avoids iterating the growth map on rows above z.
def bounded (k u z : Nat) : Nat → Nat
  | 0 => u
  | t+1 => let v := bounded k u z t
           if v ≤ z then jump k v else v
def answer (k u z : Nat) := bounded k u z (budget k u z)

theorem bound_spec {k u : Nat} (p : 0<k) (l : k<u) (z t : Nat) :
    bounded k u z t = walk k u t ∨
      (z < bounded k u z t ∧ bounded k u z t ≤ walk k u t) := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    have above := Nat.lt_of_lt_of_le l (walk_progress k u t p l).1
    have step := (jump_spec k _ p above).1
    rw [bounded,walk]
    dsimp only
    split
    · exact Or.inl (congrArg (jump k) (by omega))
    · exact Or.inr (by omega)

theorem limited {k u z : Nat} (p : 0<k) (l : k<u) (a : u ≤ z) (t : Nat) :
    bounded k u z t < z + span k (size z k) := by
  induction t with
  | zero => exact Nat.lt_of_le_of_lt a (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
  | succ t ih =>
    rw [bounded]
    dsimp only
    split
    · rename_i h
      have s := bound_spec p l z t
      have g := (walk_progress k u t p l).1
      have up := right_bound p (show k < bounded k u z t by omega)
      exact Nat.lt_of_lt_of_le up (Nat.add_le_add h (Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_left (inside k _ _ h) _)))
    · exact ih

theorem access {k u z : Nat} (p : 0<k) (l : k<u) (e : answer k u z ≤ z) :
    u ≤ answer k u z ∧ Extra (answer k u z) k ∧
      ∀ n, u ≤ n → Extra n k → answer k u z ≤ n := by
  have s := bound_spec p l z (budget k u z)
  unfold answer at e ⊢
  have id : bounded k u z (budget k u z) = walk k u (budget k u z) := by omega
  rw [id] at e ⊢
  refine ⟨(walk_progress _ _ _ p l).1,?_,fun n a h => no_overshoot p l a h _⟩
  by_cases yes : jump k (walk k u (budget k u z)) = walk k u (budget k u z)
  · exact (fixed_iff _ _ p (Nat.lt_of_lt_of_le l (walk_progress _ _ _ p l).1)).mp yes
  have miss := fun h => yes ((fixed_iff _ _ p (Nat.lt_of_lt_of_le l
      (walk_progress _ _ _ p l).1)).mpr h)
  have height := climb p l (budget k u z) miss
  have hi := inside k _ _ e
  unfold budget at height hi
  omega

theorem search {k u z : Nat} (p : 0<k) (l : k<u) : found k u z ↔ answer k u z ≤ z := by
  constructor
  · rintro ⟨n,a,b,h⟩
    have bound := no_overshoot p l a h (budget k u z)
    have s := bound_spec p l z (budget k u z)
    unfold answer
    omega
  · intro e
    obtain ⟨a,h,_⟩ := access p l e
    exact ⟨_,a,e,h⟩

end WalkPrice
