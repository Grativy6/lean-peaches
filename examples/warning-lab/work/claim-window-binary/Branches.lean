/- A one-sided test for all integers on a binary branch. Coefficient
   lists are in ascending order. The final statement is exact. -/
namespace Window.Binary
abbrev Poly := List Nat

def eval (x : Nat) : Poly → Nat
  | [] => 0
  | c :: p => c + x * eval x p

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: plus p q

def scale (c : Nat) (p : Poly) := p.map (c * ·)

def linear (a b : Nat) (p : Poly) :=
  plus (scale a p) (0 :: scale b p)

theorem eval_plus (x : Nat) (p q : Poly) :
    eval x (plus p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [plus,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,eval]
    | cons b q =>
      rw [plus,eval,eval,eval,ih,Nat.mul_add]
      omega

theorem eval_scale (x c : Nat) (p : Poly) :
    eval x (scale c p) = c * eval x p := by
  unfold scale
  induction p with
  | nil => simp [eval]
  | cons a p ih =>
    rw [List.map_cons,eval,eval,ih,Nat.mul_add,Nat.mul_left_comm x c]

theorem eval_linear (x a b : Nat) (p : Poly) :
    eval x (linear a b p) = (a+b*x) * eval x p := by
  rw [linear,eval_plus,eval_scale,eval,eval_scale,Nat.zero_add,
    Nat.add_mul,Nat.mul_assoc b,Nat.mul_left_comm x b]

def trim (M : Nat) : Poly → Poly
  | [] => []
  | c :: p =>
    let t := trim M p
    if c%M = 0 ∧ t=[] then [] else c%M :: t

theorem eval_trim (M x : Nat) (p : Poly) :
    eval x (trim M p) % M = eval x p % M := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [trim,eval]
    have e : (c%M+x*eval x (trim M p))%M = (c+x*eval x p)%M := by
      rw [Nat.mod_add_mod, ←Nat.add_mod_mod, ←Nat.mul_mod_mod, ih,
        Nat.mul_mod_mod,Nat.add_mod_mod]
    dsimp only
    split
    · rename_i guard
      rw [guard.1,guard.2,eval,Nat.mul_zero,Nat.zero_add] at e
      exact e
    · exact e

-- Evaluate a whole translated polynomial in one Horner traversal.
def shift (a : Nat) : Poly → Poly
  | [] => []
  | h :: t => plus [h] (linear a 2 (shift a t))

theorem eval_shift (a x : Nat) (p : Poly) :
    eval x (shift a p) = eval (a+2*x) p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [shift,eval_plus,eval_linear,ih]
    simp [eval]

def child (M a : Nat) (p : Poly) := trim M (shift a p)

theorem child_iff (M a x : Nat) (p : Poly) :
    M ∣ eval x (child M a p) ↔ M ∣ eval (a+2*x) p := by
  rw [child,Nat.dvd_iff_mod_eq_zero,eval_trim,eval_shift,←Nat.dvd_iff_mod_eq_zero]

def shared (M : Nat) : Poly → Nat
  | [] => M
  | h :: t => Nat.gcd h (shared M t)

theorem shared_spec (M x : Nat) (p : Poly) :
    shared M p ∣ M ∧ shared M p ∣ eval x p := by
  induction p with
  | nil => exact ⟨Nat.dvd_refl _,Nat.dvd_zero _⟩
  | cons c t ih =>
    rw [shared,eval]
    have dv := Nat.gcd_dvd_right c (shared M t)
    exact ⟨Nat.dvd_trans dv ih.1,Nat.dvd_add (Nat.gcd_dvd_left _ _)
      (Nat.dvd_trans (Nat.dvd_trans dv ih.2) (Nat.dvd_mul_left _ _))⟩

def viable (M : Nat) : Poly → Bool
  | [] => true
  | a :: t => decide (shared M t ∣ a)

theorem required (M x : Nat) (p : Poly) (eq : M ∣ eval x p) :
    viable M p = true := by
  cases p with
  | nil => rfl
  | cons a t =>
    have h := shared_spec M x t
    rw [viable,decide_eq_true_eq]
    rw [eval] at eq
    exact (Nat.dvd_add_left (Nat.dvd_trans h.2 (Nat.dvd_mul_left _ _))).mp
      (Nat.dvd_trans h.1 eq)

def collect (M : Nat) : Nat → Poly → List Nat
  | 0, p => if M ∣ eval 0 p then [0] else []
  | b+1, p =>
    if viable M p then
      (collect M b (child M 0 p)).map (2*·) ++
        (collect M b (child M 1 p)).map (fun i => 1+2*i)
    else []

theorem collect_iff (M b n : Nat) (p : Poly) :
    n ∈ collect M b p ↔ n < 2^b ∧ M ∣ eval n p := by
  induction b generalizing p n with
  | zero =>
    rw [collect,Nat.pow_zero]
    split
    · rename_i ok
      rw [List.mem_singleton]
      exact ⟨fun e => e ▸ ⟨by decide,ok⟩,fun h => by omega⟩
    · rename_i no
      refine iff_of_false (List.not_mem_nil) ?_
      rintro ⟨lt,dv⟩
      have : n=0 := by omega
      exact no (this ▸ dv)
  | succ b ih =>
    rw [collect,Nat.pow_succ]
    split
    · simp only [List.mem_append,List.mem_map,ih,child_iff,Nat.zero_add]
      constructor
      · rintro (⟨i,⟨u,d⟩,rfl⟩|⟨i,⟨u,d⟩,rfl⟩) <;> exact ⟨by omega,d⟩
      · rintro ⟨lt,dv⟩
        rcases Nat.mod_two_eq_zero_or_one n with low | high
        · left
          have eq : 2*(n/2)=n := by omega
          exact ⟨n/2,⟨by omega,eq.symm ▸ dv⟩,eq⟩
        · right
          have eq : 1+2*(n/2)=n := by omega
          exact ⟨n/2,⟨by omega,eq.symm ▸ dv⟩,eq⟩
    · rename_i no
      exact iff_of_false (List.not_mem_nil) (fun h => no (required M n p h.2))

end Window.Binary
