import ScalePlan
noncomputable section
namespace Window.PowerGap
open Window.FactorGap Window.Beyond Finset Window.K Window.Warning Window.Center

set_option exponentiation.threshold 9000
variable {s n k N C X Y P h z : ℕ}

theorem first_room (base : 256≤C) (wide : C^1024≤k)
    (cheap : P*2^h≤C^9*k) (pos : 0<P) (prior : k^2<256*n) :
    k≤C^11*first n P h := by
  have pc : 0<C := by omega
  have pk := (pow_pos pc _).trans_le wide
  let j := first n P h
  have gt : n < (j+1)*(P*2^h) :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0<P*2^h)).mp (Nat.lt_succ_self _)
  have lim : k < C^10*(j+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=k)
    rw [←pow_two k]
    calc
      _ < 256*n := prior
      _ ≤ C*((j+1)*(C^9*k)) :=
        Nat.mul_le_mul base (gt.le.trans (Nat.mul_le_mul_left _ cheap))
      _ = _ := by ring
  have live : 0<j := by
    by_contra! stop
    rw [Nat.eq_zero_of_le_zero stop,zero_add,mul_one] at lim
    exact lim.not_ge ((Nat.pow_le_pow_right pc (by decide : 10≤1024)).trans wide)
  have next : j+1≤C*j := le_trans (show j+1≤2*j by omega)
    (Nat.mul_le_mul_right _ (by omega))
  exact lim.le.trans ((Nat.mul_le_mul_left _ next).trans_eq (by
    change C^10*(C*j)=C^11*j
    ring))

theorem Run.frame (r : Run s k n) :
    let P := firstLimit (n.log2+1) k
    let C := breadth s
    k≤C^11*first n P (bands s) ∧ last n P≤C^3*k ∧
    0<first n P (bands s) ∧ first n P (bands s) ≤ last n P := by
  dsimp only
  let C := breadth s
  let P := firstLimit (n.log2+1) k
  have base : 256≤C := ample s
  have pk : 0<k := by have := r.large;omega
  have lo : k≤P := r.cut.1
  have pos := pk.trans_le lo
  have cap : P≤C^3*k := Nat.mul_le_mul_right _
    ((Nat.div_le_self _ _).trans r.bit_length.2)
  have cheap : P*2^bands s ≤ C^9*k :=
    (Nat.mul_le_mul cap (window_size s)).trans_eq (by unfold C;ring)
  have left := first_room base r.lower cheap pos r.prior
  have hi : n/P≤C^2*k := by
    apply Nat.le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self ..).trans (r.scale.trans (by
      rw [pow_two k,←mul_assoc];exact Nat.mul_le_mul_left _ lo))
  have right : last n P≤C^3*k := by
    have h : C^2*k<C^3*k := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by omega) (by decide)) pk
    exact hi.trans_lt h
  have nonempty : 0<first n P (bands s) := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at left;omega
  have sep := Nat.div_le_div_left (a:=n) (Nat.le_mul_of_pos_right P
    (Nat.two_pow_pos (bands s))) pos
  exact ⟨left,right,nonempty,sep.trans (Nat.le_succ _)⟩

theorem Run.extent (r : Run s k n) (lo : n-k≤N) (hi : N≤n) :
    let P := firstLimit (n.log2+1) k
    Extent (breadth s) k (first n P (bands s)) (last n P) N := by
  refine ⟨ample _,r.lower,r.frame.1,r.frame.2.1,?_,hi.trans r.scale⟩
  have prior := r.prior
  have past := r.past
  omega

theorem Run.clocked (r : Run s k n) :
    let P := firstLimit (n.log2+1) k
    regular n k (first n P (bands s)) (last n P) (breadth s^45) (breadth s^94) := by
  intro P d pd ld
  have e : d≤breadth s^90 := by rwa [←pow_mul] at ld
  have p : 0<breadth s^99 := by
    have := ample s
    exact pow_pos (by omega) _
  have ok := enough_money (ample s) r.lower r.frame.2.1
  exact ⟨combined ((r.extent (Nat.sub_le ..) le_rfl).fits pd e) r.frame.2.2.2 p ok,
    combined ((r.extent le_rfl (Nat.sub_le ..)).fits pd e) r.frame.2.2.2 p ok⟩

theorem Run.middle (r : Run s k n) :
    3*(middleBand n k (firstLimit (n.log2+1) k) (2^bands s)).card≤k := by
  have past := r.past
  have small : breadth s^45 ≤ k :=
    (Nat.pow_le_pow_right (by have := ample s;omega : 0<breadth s) (by decide)).trans r.lower
  have e := r.clocked
  dsimp only at e
  exact middle_quote (by omega) r.cut.1 (small.trans r.cut.1) r.frame.2.2.1 e (weight_size s)

end Window.PowerGap
