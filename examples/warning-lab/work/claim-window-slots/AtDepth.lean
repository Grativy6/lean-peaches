import SmallRows
namespace Window.Slots
open Polynomial Window.Settling Window.FiniteHits Window.K Window.Warning

def threshold (k : ℕ) := depth k + 2*samples k + 2

theorem factor_forced {k x : ℕ} {G : ℤ[X]} (d : G ∣ cleared k) (pos : 0<G.natDegree)
    (hit : Extra x k) (lo : threshold k≤x.log2) : (2:ℤ)^depth k ∣ G.eval (x:ℤ) := by
  obtain ⟨lt,b,hb⟩ := (power_iff _ _).mp hit
  let h := depth k+2*samples k
  have deg := natDegree_le_of_dvd d (cleared_degree k).1.ne_zero
  rw [(cleared_degree k).2] at deg
  have past : 2^(h+2)≤x := (Nat.le_log2 (by omega : x≠0)).mp lo
  have pay : k≤2^h := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold h;rw [sample_eq];omega))
  have large := far_larger pos deg pay past (fun i hi =>
    (sample_factor d i (by omega)).trans
      (Nat.pow_le_pow_right (by decide) (by unfold h;omega)))
  have dv := factor_value d (x:ℤ)
  rw [cleared_at,hb,Nat.cast_pow,Nat.cast_ofNat,←Int.natAbs_dvd_natAbs,
    Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at dv
  rw [←Nat.cast_ofNat (R:=ℤ) (n:=2),←Nat.cast_pow,Int.natCast_dvd]
  by_contra bad
  have miss : ¬2^(depth k+1) ∣ (G.eval (x:ℤ)).natAbs :=
    fun a => bad (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) a)
  have le := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos k) (Nat.two_pow_pos (depth k)))
    (trim_twos dv miss)
  apply large.not_ge
  apply le.trans ((Nat.mul_le_mul_right _ (factorial_height k)).trans _)
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold h;omega)

-- One more row of variables than constraints. Use the same input exponent
-- for all pairs of positive degrees up to k.
def digits (k : ℕ) := price k*(2*k-1)+1

theorem budget_eq {k : ℕ} (hk : 0<k) :
    digits k+3*samples k+2+1=depth k := by
  have e : price k*(2*k-1)+price k=depth k := by
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),depth]
  unfold digits
  rw [←e,show price k*(2*k-1)+price k=price k*(2*k-1)+(3*samples k+4) from rfl]
  omega

theorem more_inputs {a b k : ℕ} (ha : a<k) (hb : b<k) :
    (digits k+price k)*(a+b+1) < digits k*(a+1)+digits k*(b+1) := by
  have e := Nat.mul_le_mul_left (price k) (by omega : a+b+1≤2*k-1)
  have u : price k*(a+b+1)<digits k := e.trans_lt (Nat.lt_succ_self _)
  nlinarith only [u]

def signed (s : ℕ) (z : ℤ) : Fin (2^(s+2)) :=
  ⟨(z+(2:ℤ)^s).toNat % 2^(s+2),Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem signed_inj {s : ℕ} {x y : ℤ} (a : x.natAbs≤2^s) (b : y.natAbs≤2^s)
    (h : signed s x=signed s y) : x=y := by
  have e := congrArg Fin.val h
  simp only [signed,pow_add (2:ℕ) s 2] at e
  have z : ((2^s:ℕ):ℤ)=2^s := by push_cast;rfl
  have p := Nat.two_pow_pos s
  rw [Nat.mod_eq_of_lt (by omega : (x+(2:ℤ)^s).toNat < 2^s*2^2),
    Nat.mod_eq_of_lt (by omega : (y+(2:ℤ)^s).toNat < 2^s*2^2)] at e
  omega

end Window.Slots
