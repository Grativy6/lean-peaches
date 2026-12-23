import FreeAddress
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {k a w i j n m r x y b : ℕ}

theorem aligned (hi : k<2*2^m) (odd : Lift.response (2^m) r k%2=1)
    (a : x≡r [MOD 2^m]) (c : y≡r [MOD 2^m])
    (v : ways x k≡ways y k [MOD 2^b]) : x≡y [MOD 2^(m+b)] := by
  let t := r%2^m
  have resp := Lift.response_fixed m k t (r/2^m) hi
  rw [show t+2^m*(r/2^m)=r from Nat.mod_add_div _ _,odd] at resp
  have f : t+2^m*(x/2^m)=x := by rw [show t=x%2^m from Eq.symm a,Nat.mod_add_div]
  have g : t+2^m*(y/2^m)=y := by rw [show t=y%2^m from Eq.symm c,Nat.mod_add_div]
  have same := Lift.reflects m k t b hi resp.symm (x/2^m) (y/2^m)
    (by rw [Lift.column,Lift.column,f,g];exact v)
  rw [pow_add]
  have d := Nat.ModEq.add_left t (Nat.ModEq.mul_left' (2^m)
    (show x/2^m≡y/2^m [MOD 2^b] from same))
  rwa [f,g] at d

theorem have_one (H : Meter k a w s) (r b : ℕ) (act : responsive k r) :
    ∃ n, n≡r [MOD 2^k.log2] ∧ 2^b∣ways n k := by
  let q := Lift.inverse k.log2 k r 0 b
  refine ⟨r+2^k.log2*q,Nat.add_mul_mod_self_left _ _ _,Nat.modEq_zero_iff_dvd.mp ?_⟩
  exact Lift.reaches _ _ _ b _ (upper H) act

theorem centered (H : Meter k a w s) (hi : i∈s) (b : ℕ) (high : threshold s≤ b+w) :
    ∃ x, x≡i [MOD 2^radius s i] ∧ 2^b∣ways x k := by
  obtain ⟨v,p,_⟩ := H.normal.address_ok hi ((to_top hi).trans high)
  exact ⟨_,v,((genuine k).level H.factorial _ b).mp p⟩

theorem from_column (H : Meter k a w s) (act : responsive k r)
    (same : n≡r [MOD 2^k.log2]) (live : 2^(threshold s)∣ways n k)
    (hi : i∈s) (X : n≡i [MOD 2^radius s i]) : radius s i≤k.log2 := by
  rw [radius_iff]
  intro j hj ne
  have nj := mem_erase.mp hj
  have a : k.log2≤common i j := (pair_iff nj.1.symm _).mp ne
  have b := reach (le_refl (radius s i)) hj
  have c := reach (le_refl (radius s j)) (mem_erase.mpr ⟨nj.1.symm,hi⟩)
  rw [common_symm] at c
  have v := to_top nj.2
  obtain ⟨y,Y,V⟩ := centered H nj.2 (threshold s) (Nat.le_add_right _ _)
  have yr : y≡r [MOD 2^k.log2] :=
    ((Y.of_dvd (Nat.pow_dvd_pow _ (by omega))).trans ne.symm).trans
      ((X.symm.of_dvd (Nat.pow_dvd_pow _ (by omega))).trans same)
  have eq := aligned (upper H) act same yr
    ((Nat.modEq_zero_iff_dvd.mpr live).trans (Nat.modEq_zero_iff_dvd.mpr V).symm)
  have more := (eq.of_dvd (Nat.pow_dvd_pow _ (by omega : radius s j≤k.log2+threshold s))).trans Y
  exact nj.1 (no_shared nj.2 hi le_rfl le_rfl more X)

theorem active_free (H : Meter k a w s) (act : responsive k r) :
    ∃ i∈s, request s w i=0 ∧ i≡r [MOD 2^k.log2] := by
  obtain ⟨n,rn,read⟩ := have_one H r (threshold s) act
  have floor (j) (hj : j∈s) : rent s j+radius s j≤threshold s+w :=
    (to_top hj).trans (Nat.le_add_right _ _)
  have z := ((genuine k).level H.factorial n _).mpr read
  obtain ⟨i,hi,owns⟩ := variable_cover H.normal.mono H.normal.deg H.present H.normal.pay floor z
  have bound := from_column H act rn read hi owns
  have zero : request s w i=0 := by
    have v := H.exact hi
    by_contra bad
    let u := n+2^k.log2
    have same := (first_new n k.log2).1.symm.of_dvd (Nat.pow_dvd_pow _ bound)
    have dd := H.normal.precision hi owns (same.trans owns) (radius s i)
    have shift := dd.mpr same.symm
    have low : (2:R)^(1+w)∣(reports k).eval (n:R)-(reports k).eval (u:R) :=
      dvd_trans (pow_dvd_pow _ (by omega : 1+w≤rent s i+radius s i)) shift
    rw [reports_at,reports_at,Nat.cast_mul,Nat.cast_mul,←mul_sub,
        factorial_cancel H.factorial,cast_same] at low
    have uv : u≡r [MOD 2^k.log2] := (first_new n k.log2).1.symm.trans rn
    exact (first_new n k.log2).2 (aligned (upper H) act rn uv low)
  have paid := free_radius H hi zero
  rw [paid] at owns
  exact ⟨i,hi,zero,owns.symm.trans rn⟩

end Window.Addresses
