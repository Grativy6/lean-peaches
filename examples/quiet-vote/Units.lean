import Gradual

/- Count equally weighted units at one observed horizon. The number
   of units is a separate datum. An encoding capacity alone does not
   justify this hypothesis. -/
noncomputable section
namespace Units
open Pattern Flow Settlement FollowUp Moving Reserve Floor Finset
variable {w : Rates} {D N j : ℕ}

def counted (w : Rates) (N D : ℕ) :=
  0<D ∧ ∀ r, r≤N → ∃ a : ℕ, (D:ℝ)*w N r = a

def excess (w : Rates) (N j : ℕ) := 1 - (2:ℝ)^N*w N j

theorem nonnegative (h : Law w) (m : light w N j) : 0 ≤ excess w N j := by
  have g : forces w N 0 := fun _ p H l => (bounded p.1 l).1
  exact (total_floor h m).mp g

/-- If every old pattern can spend at most a votes then b votes
    must stay behind. This formula also gives the exact floor. -/
theorem division (h : Law w) (m : light w N j) (d : counted w N D) :
    ∃ a b : ℕ, (D:ℝ)*w N j=a ∧ D=2^N*a+b ∧
      excess w N j=(b:ℝ)/D := by
  obtain ⟨a,e⟩ := d.2 j m.1
  have u : (0:ℝ)<D := by exact_mod_cast d.1
  have eq : (D:ℝ)*excess w N j = D-(2:ℝ)^N*a := by
    rw [excess,mul_sub,mul_one,mul_left_comm,e]
  have g := mul_nonneg u.le (nonnegative h m)
  rw [eq] at g
  have bound : 2^N*a ≤ D := by
    exact_mod_cast (sub_nonneg.mp g)
  refine ⟨a,D-2^N*a,e,(Nat.add_sub_of_le bound).symm,?_⟩
  rw [eq_div_iff u.ne',mul_comm,eq,Nat.cast_sub bound,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

/-- The least positive imbalance in one observed row prevents at
    least one unit in the quiet row from ever leaving. -/
theorem quiet_unit (h : Law w) (d : counted w N D)
    {i} (l : i≤N) (skew : w N i < w N 0) :
    forcesAt w N 0 (1/(D:ℝ)) := by
  obtain ⟨a,u⟩ := d.2 i l
  obtain ⟨b,v⟩ := d.2 0 (by omega)
  have z : (0:ℝ)<D := by exact_mod_cast d.1
  have small : a<b := by
    have q := mul_lt_mul_of_pos_left skew z
    rw [u,v] at q
    exact_mod_cast q
  have g : (a:ℝ)+1 ≤ b := by exact_mod_cast small
  apply (receipt h _ _).mpr
  refine ⟨i,l,?_⟩
  apply le_of_mul_le_mul_left _ z
  rw [mul_add,mul_one_div_cancel z.ne',u,v]
  linarith

/-- A whole spare vote is the least positive remainder when D is
    one more than a multiple of the number of masks. -/
theorem extra (h : Law w) {k} (p : 0<N) (d : counted w N (2^N*k+1)) :
    forces w N (1/(↑(2^N*k+1:ℕ):ℝ)) := by
  obtain ⟨j,m⟩ := light_exists w N
  obtain ⟨a,b,_,eq,e⟩ := division h m d
  have l : 2≤(2:ℕ)^N := by
    exact Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤N from p)
  have g : 1≤b := by
    by_cases q : a≤k
    · have v := Nat.mul_le_mul_left (2^N) q
      omega
    have v := Nat.mul_le_mul_left (2^N) (show k+1≤a by omega)
    rw [Nat.mul_succ] at v
    omega
  apply (total_floor h m).mpr
  change _ ≤ excess w N j
  rw [e]
  exact div_le_div_of_nonneg_right (by exact_mod_cast g) (by positivity)

/-- An exactly divisible population can release everything. Any
    forced nonzero total, however, costs at least a full layer. -/
theorem complete_layers {k} (d : counted w N (2^N*k)) (m : light w N j)
    (p : 0<excess w N j) : (1:ℝ) ≤ k * excess w N j := by
  obtain ⟨a,e⟩ := d.2 j m.1
  have q : (k:ℝ)*excess w N j = (k:ℝ) - a := by
    rw [← e,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,excess]
    ring
  have z : 0<k := Nat.pos_of_mul_pos_left d.1
  have v := mul_pos (show (0:ℝ)<k by exact_mod_cast z) p
  rw [q] at v ⊢
  have l : a<k := by exact_mod_cast (sub_pos.mp v)
  have b : (a:ℝ)+1≤k := by exact_mod_cast l
  linarith

end Units
