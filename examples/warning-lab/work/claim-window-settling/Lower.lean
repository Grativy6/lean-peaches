import Unknown

namespace Window.Settling
open Window.K Window.Warning Window.Samples Window.Cover Window.Census Window.Block Finset

-- Keep just the positions that do not split when the precision rises.
def quiet (k b y : ℕ) :=
  (rows k b y).filter fun n => Lift.response (2^k.log2) n k % 2 ≠ 1

theorem reserve (k b y : ℕ) (hk : 0<k) (pos : 0<b) :
    (rows k b y).card = (quiet k b y).card + 2^zeros (k.log2+1) k := by
  rw [←mixed_formula k b y hk pos, mixed,quiet,add_comm]
  exact (card_filter_add_card_filter_not _).symm

theorem quiet_start {k a b r : ℕ} (hk : 0<k) (lo : a<b)
    (d : 2^b ∣ slope k r (stride k.log2 a)) :
    Lift.response (2^k.log2) r k%2 ≠ 1 := by
  intro odd
  have h := (responsive k k.log2 a r (Window.Binary.top k hk).2 odd).2
  have dv := (h.dvd_iff (dvd_refl _)).mp
    (dvd_trans (Nat.pow_dvd_pow _ lo) d)
  exact Nat.not_succ_le_self _ ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp dv)

theorem quiet_count {k b y : ℕ} (hk : 0 < k) (pos : 0 < b)
    (fail : forest k b y = none) :
    2^(b-b/2) ≤ (quiet k b y).card := by
  obtain ⟨r,lt,d,all⟩ := filled hk fail
  let m := k.log2
  let a := b/2
  let q := stride m a
  have qp : 0 < q := Nat.two_pow_pos _
  have silent := quiet_start hk (by omega : b/2 < b) d
  have top := (Window.Binary.top k hk).2
  rw [←card_range (2^(b-b/2))]
  apply card_le_card_of_injOn (fun t => r+q*t)
  · intro t h
    apply mem_filter.mpr
    dsimp only
    refine ⟨mem_rows.mpr ⟨?_,(all t).symm⟩,?_⟩
    · have eq : 2^(k.log2+b)=q*2^(b-b/2) := by
        unfold q stride m a
        rw [←pow_add,show k.log2+b/2+(b-b/2)=k.log2+b by omega]
      rw [eq]
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (show t+1 ≤ _ from mem_range.mp h))
      rw [Nat.mul_succ,Nat.add_comm r]
      exact Nat.add_lt_add_left lt _
    · have eq : q*t = 2^k.log2 * (2^a*t) := by
        unfold q m stride
        rw [pow_add,mul_assoc]
      rw [eq,Lift.response_fixed _ _ _ _ top]
      exact silent
  · intro i _ j _ e
    exact Nat.mul_left_cancel qp (Nat.add_left_cancel e)

def line (k b : ℕ) := 2^((b+1)/2)+2^zeros (k.log2+1) k

theorem many {k b y : ℕ} (hk : 0<k) (pos : 0<b) (fail : forest k b y = none) :
    line k b ≤ (rows k b y).card := by
  rw [reserve _ _ _ hk pos,line,show (b+1)/2=b-b/2 by omega]
  exact Nat.add_le_add_right (quiet_count hk pos fail) _

theorem small_settles {k b y : ℕ} (hk : 0<k) (pos : 0<b) (small : now k b y < line k b) :
    forest k b y = some (now k b y) := by
  rw [now_exact] at small ⊢
  cases e : forest k b y with
  | none => exact ((not_le.mpr small) (many hk pos e)).elim
  | some n => rw [whole e b y le_rfl (Nat.ModEq.refl _)]

theorem not_enough {k b y : ℕ} (hk : 0<k) (pos : 0<b) (fail : forest k b y = none) :
    ¬Given k b y ((b+1)/2) := by
  rw [private_iff k b y _ hk pos,width_iff,now_exact]
  have more := many hk pos fail
  unfold line at more
  have := Nat.two_pow_pos (zeros (k.log2+1) k)
  omega

end Window.Settling
