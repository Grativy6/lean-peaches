import Heights
noncomputable section
namespace Window.FiniteHits
open Polynomial

def Reduced (F P R : ℤ[X]) (limit : ℕ) : Prop :=
  Box R (F.natDegree-1) limit ∧ F ∣ P-R

theorem reduce_step {F P : ℤ[X]} {d h H : ℕ}
    (mon : F.Monic) (cost : Box F F.natDegree (2^h)) (pos : 0<F.natDegree)
    (size : Box P d H) (room : F.natDegree≤d) :
    ∃ Q : ℤ[X], Box Q (d-1) (H*2^(h+1)) ∧ F ∣ P-Q := by
  let a := d-F.natDegree
  let u := P.coeff d
  let W := C u * (F * X^a)
  have e : F.natDegree + a=d := Nat.add_sub_of_le room
  have bw : Box W d (H*2^h) := ((cost.shift a).scale u).widen e.le
    (Nat.mul_le_mul_right _ (size.bound _))
  have q := (size.sub bw).widen le_rfl
    (show H+H*2^h ≤ H*2^(h+1) by
      rw [pow_succ, ←mul_assoc]
      have := Nat.le_mul_of_pos_right H (Nat.two_pow_pos h)
      omega)
  have zero : (P-W).coeff d = 0 := by
    rw [coeff_sub,show W=C u * (F*X^a) from rfl,coeff_C_mul,coeff_mul_X_pow',
      ite_eq_left (by omega : a ≤ d),show d-a=F.natDegree by omega,
      coeff_natDegree,mon.leadingCoeff,mul_one]
    exact sub_self _
  have less : (P-W).natDegree ≤ d-1 := by
    have nz : P-W≠0 → (P-W).natDegree≠d := by
      intro ne eq
      apply leadingCoeff_ne_zero.mpr ne
      rwa [leadingCoeff,eq]
    by_cases eq : P-W=0
    · simp [eq]
    · have := q.deg
      have := nz eq
      omega
  refine ⟨P-W,⟨less,q.bound⟩,?_⟩
  rw [sub_sub_cancel]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem reduce_all {F : ℤ[X]} {h : ℕ} (mon : F.Monic)
    (cost : Box F F.natDegree (2^h)) (pos : 0<F.natDegree)
    (d H : ℕ) (P : ℤ[X]) (p : Box P d H) :
    ∃ R : ℤ[X], Reduced F P R (H*(2^(h+1))^d) := by
  induction d generalizing H P with
  | zero =>
    exact ⟨P,p.widen (Nat.zero_le _) (by simp),by simp⟩
  | succ d ih =>
    by_cases le : F.natDegree ≤ d+1
    · obtain ⟨Q,b,dv⟩ := reduce_step mon cost pos p le
      obtain ⟨R,s,r⟩ := ih _ Q b
      refine ⟨R,?_,by simpa only [sub_add_sub_cancel] using dvd_add dv r⟩
      rw [pow_succ' _ d,←mul_assoc]
      exact s
    · exact ⟨P,p.widen (by omega) (Nat.le_mul_of_pos_right _ (by positivity)),by simp⟩

-- The encoded remainder has k coefficients. Every coefficient lies
-- between -2^s and 2^s inclusive, so s+2 binary digits suffice.
def code (k s : ℕ) (R : ℤ[X]) (i : Fin k) : Fin (2^(s+2)) :=
  ⟨((R.coeff i.val + (2:ℤ)^s).toNat) % 2^(s+2),Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem code_eq {k s : ℕ} {R S : ℤ[X]} (pos : 0<k)
    (r : Box R (k-1) (2^s)) (u : Box S (k-1) (2^s))
    (same : code k s R = code k s S) : R=S := by
  ext j
  by_cases low : j<k
  · have t := congrArg Fin.val (congrFun same ⟨j,low⟩)
    simp only [code,pow_add (2:ℕ) s 2] at t
    have a := r.bound j
    have b := u.bound j
    have z : ((2^s:ℕ):ℤ) = 2^s := by push_cast;rfl
    have p := Nat.two_pow_pos s
    rw [Nat.mod_eq_of_lt (by omega : (R.coeff j + (2:ℤ)^s).toNat < 2^s*2^2),
        Nat.mod_eq_of_lt (by omega : (S.coeff j + (2:ℤ)^s).toNat < 2^s*2^2)] at t
    omega
  · have l : k-1 < j := by omega
    rw [coeff_eq_zero_of_natDegree_lt (r.deg.trans_lt l),
        coeff_eq_zero_of_natDegree_lt (u.deg.trans_lt l)]

end Window.FiniteHits
