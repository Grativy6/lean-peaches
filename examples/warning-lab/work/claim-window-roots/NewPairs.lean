import Weighted
noncomputable section
namespace Window.Roots
open Window.Settling Window.FiniteHits Window.Slots Polynomial

-- Retain the original dimension count. Only the cost of each reduction
-- step changes. The original leading coefficient is still exactly one.
theorem tight_pair {k m d L s : ℕ} (pos : 0<k)
    (eq : s=d+1+L+(perStep k+1)*(d+1)) (test : (s+2)*k*m < 2*(L*(d+1))) :
    ∃ A B : ℤ[X], Box A d (2^(L+1)) ∧ Box B d (2^(L+1)) ∧
      (A≠0 ∨ B≠0) ∧ Diagonal (cleared k) m A B := by
  have deg := (cleared_degree k).2
  have step (v : Pair d L) (i : Fin m) :
      ∃ R, Reduced (cleared k) (hasseDeriv i.val (build v.1) + X*hasseDeriv i.val (build v.2)) R (2^s) := by
    rw [eq,pow_add,pow_add,pow_mul]
    exact cheap_reduction ((build_box v.1).pair (build_box v.2) i.val)
  choose R hr using step
  obtain ⟨u,v,ne,same⟩ := capacity test (fun w i => code k s (R w i))
  refine ⟨build u.1-build v.1,build u.2-build v.2,?_,?_,?_,?_⟩
  · rw [pow_succ,mul_two]
    exact (build_box u.1).sub (build_box v.1)
  · rw [pow_succ,mul_two]
    exact (build_box u.2).sub (build_box v.2)
  · by_contra! e
    exact ne (Prod.ext (build_inj (sub_eq_zero.mp e.1)) (build_inj (sub_eq_zero.mp e.2)))
  · intro j hj
    let i : Fin m := ⟨j,hj⟩
    have e : R u i = R v i := code_eq pos
      (by rw [←deg];exact (hr u i).1) (by rw [←deg];exact (hr v i).1) (congrFun same i)
    have dv := dvd_sub (hr u i).2 (hr v i).2
    rw [e,sub_sub_sub_cancel_right] at dv
    rw [map_sub,map_sub,mul_sub,sub_add_sub_comm]
    exact dv

def shortPrice (k : ℕ) := (13*k+1)*(perStep k+2)+2
def shortBits (k : ℕ) := (7*shortPrice k)/2+1
def longBits (k : ℕ) := (16*k+1)*((perStep k+2)*(16*k+2)+2)+1

theorem tight_short {k : ℕ} (hk : 0<k) :
    ∃ A B : ℤ[X], Box A (13*k) (2^shortBits k) ∧ Box B (13*k) (2^shortBits k) ∧
      (A≠0 ∨ B≠0) ∧ Diagonal (cleared k) 20 A B := by
  let L := 7*shortPrice k/2
  apply tight_pair (k:=k) (d:=13*k) (m:=20) (L:=L) hk rfl
  have e : 13*k+1+L+(perStep k+1)*(13*k+1)+2 = L+shortPrice k := by
    unfold shortPrice
    ring
  have big : 20*shortPrice k≤6*L := by unfold L shortPrice;omega
  have p : 0<L := by unfold L shortPrice;omega
  have v := Nat.mul_le_mul_right k big
  rw [e]
  nlinarith only [v,p]

theorem tight_long {k t : ℕ} (hk : 0<k) (pt : 0<t) :
    ∃ A B : ℤ[X], Box A ((16*k+1)*t) (2^(longBits k*t)) ∧
      Box B ((16*k+1)*t) (2^(longBits k*t)) ∧
      (A≠0 ∨ B≠0) ∧ Diagonal (cleared k) (32*t) A B := by
  obtain ⟨A,B,sa,sb,ne,diag⟩ := tight_pair hk rfl (spare_room k (perStep k) t pt)
  let K := (16*k+1)*((perStep k+2)*(16*k+2)+2)
  have pay : 2^(K*t+1) ≤ 2^(longBits k*t) := Nat.pow_le_pow_right (by decide) (by
    change K*t+1≤(K+1)*t
    rw [Nat.add_mul,one_mul]
    omega)
  exact ⟨A,B,sa.widen le_rfl pay,sb.widen le_rfl pay,ne,diag⟩

def bound (k : ℕ) :=
  max (threshold k) (max (8*shortPrice k) (wrBits (13*k) (shortBits k)+2))

theorem cheaper {k : ℕ} (hk : 16≤k) : bound k ≤ budget k := by
  have fee : perStep k ≤ Window.Difference.cost k := by
    have := Nat.mul_le_mul_right (k.log2+2) hk
    unfold perStep Window.Difference.cost
    omega
  have p : shortPrice k≤unitCost k := by
    unfold shortPrice unitCost
    gcongr
  have u : shortBits k≤sizeBits k := by unfold shortBits sizeBits;omega
  exact max_le (budget_base hk) (max_le (Nat.mul_le_mul_left _ p)
    (le_trans (by unfold wrBits;omega) (size_room hk)))

end Window.Roots
