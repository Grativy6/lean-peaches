import TwoIntervals

namespace Window.Growing
open Window.K Window.Warning Window.Meters

variable {k m n d L r s b a x y : ℕ}

theorem upper (n k : ℕ) : ways n k ≤ (n+1)^k := by
  induction n generalizing k with
  | zero => simp [ways]
  | succ n ih =>
    cases k with
    | zero => simp [zero_limit]
    | succ k =>
      rw [ways,pow_succ]
      have eq : (n+1)^(k+1)+(n+1)^k = (n+1)^k*(n+1+1) := by rw [pow_succ]; ring
      exact (Nat.add_le_add (ih (k+1)) (ih k)).trans
        (eq.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)))

theorem floor_bound (hk : 0<k) (hm : Odd m) (d L : ℕ) :
    k<(2^L+1)*(stepSize k m d*k) := by
  have ps := step_positive (k:=k) (d:=d) hm
  have p := Nat.le_mul_of_pos_left k ps
  exact p.trans_lt (by rw [Nat.add_mul,one_mul];have := Nat.mul_pos (Nat.two_pow_pos L) (Nat.mul_pos ps hk);omega)

theorem fit (lt : r<stepSize k m d) (L : ℕ) :
    r+(2^L+1)*(stepSize k m d*k)+1≤2^(L+d+charge k m) := by
  let s := stepSize k m d
  have c := Nat.le_pow_clog (by decide : 1<2) ((2*k+1)*cycle k m)
  calc
    _ ≤ ((2^L+1)*k+1)*s := by unfold s;rw [Nat.add_mul _ 1,one_mul];nlinarith
    _ ≤ 2^L*(2*k+1)*s := by
        apply Nat.mul_le_mul_right
        have a := Nat.one_le_two_pow (n:=L)
        nlinarith
    _ = 2^(L+d+k.log2)*((2*k+1)*cycle k m) := by
        dsimp [s,stepSize]
        rw [pow_add,pow_add,pow_add]
        ring
    _ ≤ _ := by
      unfold charge
      rw [←Nat.add_assoc (L+d),pow_add _ (L+d+k.log2)]
      exact Nat.mul_le_mul_left _ c

theorem lengths (hk : 0<k) (room : Room k m b L d) :
    L+d+charge k m≤b/k := (Nat.le_div_iff_mul_le hk).mpr
      (by rw [Nat.mul_comm];exact room)

theorem enough (hk : 0<k) (hm : Odd m) (room : Room k m b L d)
    (att : Attainable k m b) : ∃ n, Echo k (2^d*m) L n b := by
  obtain ⟨r,lt,along⟩ := both_targets hk hm att d
  let s := stepSize k m d
  let x := r+(2^L+1)*(s*k)
  have low : ways x k ≤ 2^b := by
    apply (upper x k).trans
    have start : x+1≤2^(L+d+charge k m) := fit lt L
    apply (Nat.pow_le_pow_left start k).trans
    rw [←pow_mul,Nat.mul_comm _ k]
    exact Nat.pow_le_pow_right (by decide) room
  have high : (2^L+1)*(s*k)<x+1 := by unfold x;omega
  obtain ⟨n,late,align,above,near⟩ := cross hk (step_positive hm) _ _ high low
  have p := floor_bound hk hm d L
  have small : L≤b := by
    have := (lengths hk room).trans (Nat.div_le_self b k)
    omega
  obtain ⟨a,h⟩ := high_digits small above near
  have link : x ≡ r [MOD s] := by
    unfold x
    rw [Nat.mul_comm s k,←Nat.mul_assoc]
    exact Nat.add_mul_mod_self_right _ _ _
  have beyond : k<n := by unfold x s at late;omega
  refine ⟨n,beyond,small,above,a,h,along n (align.trans link),?_⟩
  intro hit
  obtain ⟨_,v,e⟩ := (power_iff _ _).mp hit
  rw [e,Nat.log2_two_pow] at a
  exact above.ne (by rw [e,a])

theorem attainable_iff (hk : 0<k) (hm : Odd m) (room : Room k m b L d) :
    (∃ n, Echo k (2^d*m) L n b) ↔ Attainable k m b := by
  refine ⟨?_,enough hk hm room⟩
  rintro ⟨n,_,_,_,_,_,e,_⟩
  exact ⟨n,e.of_dvd (dvd_mul_left _ _)⟩

end Window.Growing
