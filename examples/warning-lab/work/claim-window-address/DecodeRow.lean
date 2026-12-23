import Packing
namespace Window.Address
variable {m a t L : ℕ}

theorem shorter (x : ℤ) {s L : ℕ} (le : s≤L) :
    takeBits L x % 2^s=takeBits s x := by
  have h : 0≤x % (2:ℤ)^L := Int.emod_nonneg _ (by positivity)
  have e := Int.toNat_emod h (show (0:ℤ)≤2^s by positivity)
  rw [Int.emod_emod_of_dvd _ (pow_dvd_pow _ le)] at e
  simp only [Int.toNat_pow_of_nonneg (by decide : (0:ℤ)≤2)] at e
  exact e.symm

theorem choice (n j : ℕ) :
    n%2^(j+1)=n%2^j ∨ n%2^(j+1)=n%2^j+2^j := by
  have e := Nat.mod_add_div (n%(2^j*2)) (2^j)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at e
  rw [pow_succ]
  rcases Nat.mod_two_eq_zero_or_one (n/2^j) with g|g <;> simp [g] at e <;> omega

-- Add one binary place. The lower candidate wins precisely
-- when its next observed bit matches the received one.
def recover (m a t b w : ℕ) : ℕ → ℕ
  | 0 => b
  | L+1 =>
    let r := recover m a t b w L
    if seen m t (L+1) r = w%2^(L+1) then r else r+2^(a+L)

theorem works (h : Resolves m a t) (n b w : ℕ) (low : n%2^a=b)
    (obs : w%2^L=seen m t L n) : recover m a t b w L=n%2^(a+L) := by
  induction L with
  | zero => exact low.symm
  | succ L ih =>
    have p : w%2^L=seen m t L n := by
      rw [←Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow 2 (Nat.le_succ L)),obs]
      exact shorter _ (Nat.le_succ _)
    rw [recover,ih p,obs]
    let r := n%2^(a+L)
    have small : r<2^(a+(L+1)) :=
      (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have e : r%2^a=n%2^a := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : a≤a+L))
    dsimp only
    split
    · next eq =>
        have same := (together h (L+1) r n).mpr ⟨e,eq⟩
        rw [Nat.mod_eq_of_lt small] at same
        exact same
    · next bad =>
        have options := choice n (a+L)
        rw [Nat.add_assoc] at options
        rcases options with opt|opt
        · exact (bad ((together h (L+1) r n).mp ((Nat.mod_eq_of_lt small).trans opt.symm)).2).elim
        · exact opt.symm

theorem decode (h : Resolves m a t) (n L : ℕ) :
    recover m a t (n%2^a) (seen m t L n) L=n%2^(a+L) :=
  works h _ _ _ rfl (Nat.mod_eq_of_lt (below _ _))

theorem exact_bits (h : Resolves m a t) (L b : ℕ) : Adequate m a t L b ↔ a≤b := by
  refine ⟨required _,fun room => ?_⟩
  have lim : 2^a≤2^b := Nat.pow_le_pow_right (by decide) room
  exact ⟨fun n => ⟨n%2^a,(Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le lim⟩,
    fun w r => recover m a t r.val w L,fun n => decode h n L⟩

end Window.Address
