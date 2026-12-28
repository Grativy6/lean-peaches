import PassOn

/- Room A's fourth price, with both powers left symbolic. -/
namespace SignedStep
open Steps
set_option maxRecDepth 32768
set_option exponentiation.threshold 16384

def wins (u v k n : Nat) := 2^(512*u)*k^1025 < (2^v*n)^512
def safe (e u v : Nat) := ∀ k n, 2^e≤k → model k n → wins u v k n
variable {e s u v k n : Nat}

theorem step (u v k s : Nat) (p : 0<k) :
    wins u v k ((2^s*k)^2) ↔ 2^(512*u)*k<2^(512*v+1024*s) := by
  unfold wins
  rw [mul_pow (2^v),power_id,←pow_mul,mul_comm v 512,←mul_assoc,←pow_add,
    show k^1025=k*k^1024 from pow_succ' k 1024,←mul_assoc]
  exact mul_lt_mul_iff_of_pos_right (by positivity)

theorem attains (lo : 2^atCost s≤k) (hi : k<2^atCost (s+1)) :
    model k ((2^s*k)^2) := by
  have p : 4≤k := le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (show 2≤atCost s by unfold atCost;omega)) lo
  have big := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left k (Nat.two_pow_pos s)) 2
  refine ⟨by omega,by nlinarith,by nlinarith,fun _ => by nlinarith,admissible hi⟩

theorem optimal (e s u v : Nat) (lo : atCost s≤e) (hi : e<atCost (s+1)) :
    safe e u v ↔ 512*u+atCost (s+1)≤512*v+1024*s := by
  constructor
  · intro h
    let x := atCost (s+1)-1
    have ep : e≤x := by unfold x;omega
    have p := Nat.pow_le_pow_right (by decide : 0<2) ep
    have applyStep := h _ _ p (attains (s:=s)
      (Nat.pow_le_pow_right (by decide) (lo.trans ep))
      (Nat.pow_lt_pow_right (by decide) (by omega)))
    have fee := (step _ _ _ _ (Nat.two_pow_pos x)).mp applyStep
    rw [←pow_add,Nat.pow_lt_pow_iff_right (by decide : 1<2)] at fee
    unfold x at fee
    omega
  · intro price k n ge h
    obtain ⟨t,l,openAt,top⟩ := bracket ((Nat.pow_le_pow_right (by decide) lo).trans ge)
    have test : wins u v k ((2^t*k)^2) := by
      rw [step _ _ _ _ h.1]
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left top (Nat.two_pow_pos _))
      rw [←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold atCost at *
      omega
    exact test.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (h.2.2.2.2 t openAt)) _)

theorem room_a (u : Nat) : safe 8192 u 0 ↔ u≤161 := by
  rw [optimal 8192 89 _ _ (by decide) (by decide)]
  unfold atCost
  omega

set_option exponentiation.threshold 100000 in
theorem equality :
    let k := (2:Nat)^8192
    let n := (2^89*k)^2
    model k n ∧ 2^(512*162)*k^1025=n^512 := by
  intro k n
  refine ⟨attains (s:=89) (Nat.pow_le_pow_right (by decide) (by decide : atCost 89≤8192))
    (Nat.pow_lt_pow_right (by decide) (by decide : 8192<atCost 90)),?_⟩
  unfold n
  rw [power_id,show k^1025=k*k^1024 from pow_succ' k 1024,←mul_assoc]
  apply congrArg (fun y => y*k^1024)
  exact (pow_add (2:Nat) (512*162) 8192).symm

theorem actual (k n : Nat) (big : 2^8192≤k) (hit : Window.Warning.Extra n k)
    (late : n≠2*k+1) : 2^(512*161)*k^1025<n^512 := by
  have h := (room_a 161).mpr le_rfl k n big
    (real_model ⟨(Nat.two_pow_pos _).trans_le big,hit,late⟩)
  unfold wins at h
  rw [pow_zero,one_mul] at h
  exact h

end SignedStep
