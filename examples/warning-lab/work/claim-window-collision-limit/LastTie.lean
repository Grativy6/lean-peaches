import ExactTie
namespace Window.FixedPair
open Window.PrimeBand

-- The leading binary index bounds the number of exact divisions by 17.
def divide : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => if n%17=0 then divide k (n/17)+1 else 0

instance (a v : ℤ) : Decidable (Node a v) := by unfold Node;infer_instance

def depth (a v : ℤ) :=
  if Node a v then
    let g := shared a v
    divide g.log2 g
  else 0

variable {a v : ℤ} {n k d b : ℕ}

theorem strip : 17^(d+1)∣n ↔ n%17=0 ∧ 17^d∣n/17 := by
  rw [pow_succ',←Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    have l := dvd_trans (dvd_mul_right _ _) h
    exact ⟨l,(Nat.dvd_div_iff_mul_dvd l).mpr h⟩
  · rintro ⟨l,r⟩
    exact (Nat.dvd_div_iff_mul_dvd l).mp r

theorem paid (k n d : ℕ) :
    d≤divide k n ↔ d≤k ∧ 17^d∣n := by
  induction k generalizing n d with
  | zero =>
    rw [divide]
    constructor
    · intro e;rw [show d=0 by omega,pow_zero];exact ⟨le_rfl,one_dvd _⟩
    · exact And.left
  | succ k ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [divide,strip]
      split
      · next h => rw [Nat.succ_le_succ_iff,Nat.succ_le_succ_iff,ih,and_iff_right h]
      · next h => simp [h]

theorem bound (pos : 0<n) (d : ℕ) :
    d≤divide n.log2 n ↔ 17^d ∣ n := by
  rw [paid]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact (Nat.le_log2 pos.ne').mpr ((Nat.pow_le_pow_left (by decide : 2≤17) d).trans
    (Nat.le_of_dvd pos h))

theorem exact_depth (deep : 0<d) :
    Tied d a v ↔ d≤depth a v := by
  rw [tied_iff deep,depth]
  split
  · next h =>
    simp only [and_iff_right h,bound (shared_positive a v)]
  · next h => simp [h,deep.ne']

theorem fixed_unties (a v : ℤ) :
    ¬Tied (depth a v+1) a v :=
  mt (exact_depth (Nat.succ_pos _)).mp (by omega)

theorem readings_unique (large : depth a v < d) {x y : ℕ}
    (u : Fits (17^d) a v x) (w : Fits (17^d) a v y) :
    x ≡ y [MOD 17^d] := by
  by_contra h
  exact large.not_ge ((exact_depth (by omega)).mp (show Tied d a v from ⟨x,y,u,w,h⟩))

theorem universal_tie (deep : 0<d) : ∃ a v, d≤depth a v := by
  obtain ⟨x,_,y,_,tie⟩ := one_twin deep
  refine ⟨atRow count16 x,atRow fit16 x,(exact_depth deep).mp
    ⟨x,y,⟨Int.ModEq.refl _,Int.ModEq.refl _⟩,tie.2.2.symm,?_⟩⟩
  intro e
  have same : x%17=y%17 := e.of_dvd (dvd_pow_self _ deep.ne')
  have := tie.1
  have := tie.2.1
  omega

def forExponent (b : ℕ) := depth (left b) (rightWord b)

theorem target_iff (deep : 0<d) :
    (∃ n m, Seen (17^d) b n ∧ Seen (17^d) b m ∧ ¬n ≡ m [MOD 17^d]) ↔
    d≤forExponent b := exact_depth deep

theorem cost_if_two (pay : 2≤forExponent b) : b%136=1 := by
  obtain ⟨_,_,x,y,ne⟩ := (target_iff (by decide : 0<2)).mpr pay
  exact tie_price le_rfl x y ne

end Window.FixedPair
