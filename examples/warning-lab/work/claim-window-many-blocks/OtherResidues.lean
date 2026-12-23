import RootComparison
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {u t r d g i x y v : ℕ}

-- An odd multiplier times the same odd unit preserves exact depth.
theorem shallow_value (h : Regular u t r) (ox : Odd x)
    (e : HasDepth ((x-1).choose d) v) (lo : 2*t+v<2*u-2) :
    HasDepth (count u d r x) (u+2*t+v) := by
  have a := h.high
  obtain ⟨f,_,o,F⟩ := h.blocks d
  obtain ⟨z,oz,eq⟩ := depth_form e
  have s := past_high (by omega : 3≤u) d ox
  obtain ⟨b,B⟩ := dvd_trans (pow_dvd_pow (2:R) lo) s
  have m := (((Block.One.ofOdd ox).mul (negative_one d)).mul (Block.One.ofOdd oz)).mul (o x)
  apply depth_of_form (m.add (dvd_mul_right 2 ((x:R)*b)))
  rw [read_blocks (by omega) ox.pos d h.pos h.cap,F,B,signed,eq,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  simp only [pow_add]
  ring

theorem outside_factor (X : LaneAt g i x) (lt : d < i) (hi : i≤2^(g+1)) :
    ∃ z : R, Block.One z ∧ ((x-1).choose d:R)=((i-1).choose d:R)*z := by
  have ix := X.1
  induction d with
  | zero => exact ⟨1,by simp [Block.One],by simp⟩
  | succ d ih =>
    obtain ⟨z,oz,H⟩ := ih (by omega)
    have a : i-1-d < 2^(g+1) := by omega
    obtain ⟨b,B⟩ := small_dvd (i-1-d) g (fun h =>
      a.not_ge (Nat.le_of_dvd (by omega) h))
    obtain ⟨c,C⟩ := lane_factor X
    rw [pow_succ,B] at C
    have e : ((x-1-d:ℕ):R)=((i-1-d:ℕ):R)*(1+2*b*c) := by
      push_cast [show d≤ x-1 by omega,show d≤ i-1 by omega,
        show 1≤ x by omega,show 1≤ i by omega] at C ⊢
      linear_combination C
    have rise (n : ℕ) :
        ((d+1:ℕ):R)*(n.choose (d+1):R) = ((n-d:ℕ):R)*(n.choose d:R) := by
      have p : (d+1)*n.choose (d+1)=(n-d)*n.choose d := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos d)
        rw [←mul_assoc,mul_comm (Nat.factorial d),←Nat.factorial_succ,
          ←Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_succ,
          Nat.descFactorial_eq_factorial_mul_choose]
        ring
      exact_mod_cast p
    have unit : Block.One (1+2*b*c) := ⟨b*c,by ring⟩
    refine ⟨_,oz.mul unit,?_⟩
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_pos d).ne' :
      ((d+1:ℕ):R)≠0)
    rw [rise,←mul_assoc,rise,e,H]
    ring

theorem outside_price (X : LaneAt g i x) (lt : d < i) (hi : i≤2^(g+1))
    (e : HasDepth ((i-1).choose d) v) : HasDepth ((x-1).choose d) v := by
  obtain ⟨z,oz,H⟩ := outside_factor X lt hi
  obtain ⟨m,om,M⟩ := depth_form e
  apply depth_of_form ((Block.One.ofOdd om).mul oz)
  rw [H,M,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

theorem outside_bill (pd : 0 < d) (lt : d < i) (hi : i≤2^(g+1))
    (e : HasDepth ((i-1).choose d) v) : v≤g := by
  have h := e.1
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_pos (by omega : d≤ i-1)).ne'] at h
  have p : (2:ℕ)^v≤ i-1 := (Nat.pow_le_pow_right (by decide) h).trans
    (Nat.pow_factorization_choose_le (by omega))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (p.trans_lt (by omega : i-1<2^(g+1)))
  omega

theorem other_value (h : Regular u t r) (pd : 0 < d) (lt : d < i) (hi : i≤2^(g+1))
    (ox : Odd x) (X : LaneAt g i x) (lo : 2*t+g<2*u-2) :
    HasDepth (count u d r x) (u+2*t+((i-1).choose d).trailingZeros) := by
  have dep := true_depth (Nat.choose_pos (by omega : d≤ i-1))
  have := outside_bill pd lt hi dep
  exact shallow_value h ox (outside_price X lt hi dep) (by omega)

end Window.Many
