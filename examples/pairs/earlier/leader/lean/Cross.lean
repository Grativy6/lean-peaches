import Balance
namespace TwoDesks
open BlindReview
def mismatch (N r i j : Nat) :=
  ∃ a b : Fin N, a.val=i ∧ b.val=j ∧ (Possible r a b ∨ Possible r b a)

theorem opposite {N k t i j : Nat} (room : k+t < N) (pos : 0 < k)
    (lt : i < j) (hi : j < N) :
    clash N k t i j ↔ ¬mismatch N (k+t+1) i j := by
  rw [crossed room pos (by omega) hi]
  unfold OpenDraw.dist
  rw [ite_eq_left (by omega : i ≤ j), ite_eq_right (by omega : ¬ j ≤ i)]
  constructor
  · rintro ⟨_,r,_,s⟩ ⟨a,b,u,v,e⟩
    unfold Possible steps at e
    rw [ite_eq_left (by omega : a.val ≤ b.val), ite_eq_right (by omega : ¬ b.val ≤ a.val)] at e
    omega
  · intro h
    have a : ¬(N+i-j ≥ k+t+1 ∨ j-i ≥ k+t+1) := by
      intro e
      apply h
      refine ⟨⟨i,by omega⟩,⟨j,hi⟩,rfl,rfl,?_⟩
      simp only [Possible,steps,ite_eq_left (by omega : i ≤ j),ite_eq_right (by omega : ¬j ≤ i)]
      omega
    omega

def band (i : Nat) := i/2
def stripe (i : Nat) := i%2

theorem four :
    vote 4 1 1 band ∧ ¬vote 4 1 1 stripe ∧
    seating 4 3 stripe ∧ ¬seating 4 3 band := by
  rw [vote_iff (by decide : 1+1 < 4) (by decide),
      vote_iff (by decide : 1+1 < 4) (by decide),
      seating_iff (by decide : 3 ≤ 4), seating_iff (by decide : 3 ≤ 4)]
  unfold tight apart band stripe
  exact ⟨by intros; omega,fun h => by have := h 0 2 (by decide) (by decide) rfl;omega,
    by intros;omega,fun h => by have := h 0 1 (by decide) (by decide) rfl;omega⟩

def twoPrices (N r m u v : Nat) :=
  N ≤ m * width N (N+1-r) ∧ minimum N r ≤ u ∧ minimum N r ≤ v

theorem required {N k t m u v : Nat} (room : k+t < N) (pos : 0 < k) :
    (offer N k t m ∧ CanReview N (k+t+1) u v) ↔ twoPrices N (k+t+1) m u v := by
  unfold twoPrices
  rw [vote_price room pos, review_iff (by omega) room,show N+1-(k+t+1)=N-(k+t) by omega]

def full (N h : Nat) := charge N h * ((N-1)/(N/h)+1) = N

private theorem exact_div {N a b : Nat} (p : 0 < a) (n : 0 < N) (e : b*a=N) :
    (N-1)/a + 1 = b := by
  have lo := (Nat.div_lt_iff_lt_mul p).mpr (show N-1 < b*a by omega)
  have hi := Nat.lt_div_mul_add (a := N-1) p
  apply Nat.le_antisymm (by omega)
  apply Nat.le_of_not_gt
  intro t
  have v := Nat.mul_lt_mul_of_pos_right t p
  rw [Nat.succ_mul] at v
  omega

/-- Arithmetic test for the two minimum counts to multiply to exactly N. -/
theorem rectangle {N h : Nat} (p : 0 < h) (s : h ≤ N) :
    full N h ↔ N < 2*h ∨ N%h = 0 := by
  have posN : 0 < N := by omega
  have qpos : 0 < N/h := Nat.div_pos s p
  have x := Nat.div_add_mod N h
  have y := Nat.mod_lt N p
  have B : N ≤ ((N-1)/(N/h)+1)*(N/h) := by
    have c := Nat.lt_div_mul_add (a := N-1) qpos
    rw [Nat.succ_mul]
    omega
  unfold full charge width
  split
  next many =>
    constructor
    · intro g
      by_cases z : N%h=0
      · exact Or.inr z
      have u : (N/h) + 1 ≤ (N-1)/h + 1 := by
        apply Nat.succ_le_succ
        apply (Nat.le_div_iff_mul_le p).mpr
        rw [Nat.mul_comm]
        omega
      have m := Nat.mul_le_mul_right ((N-1)/(N/h)+1) u
      rw [Nat.succ_mul,Nat.mul_comm (N/h)] at m
      have := Nat.zero_le ((N-1)/(N/h))
      omega
    · rintro (bad|z)
      · omega
      rw [z,Nat.add_zero] at x
      have a := exact_div p posN ((Nat.mul_comm (N/h) h).trans x)
      have d := exact_div qpos posN x
      rw [a,d,Nat.mul_comm]
      exact x
  next few =>
    have one : N/h = 1 := by
      have := (Nat.div_lt_iff_lt_mul p).mpr (show N < 2*h by omega)
      omega
    have a := Nat.div_eq_of_lt (show N-1 < N by omega)
    rw [one, Nat.div_one,a]
    simp
    omega
end TwoDesks
