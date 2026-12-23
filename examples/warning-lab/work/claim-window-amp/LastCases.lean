import WholeRows
namespace Window.Amp

def load (k n : ℕ) := (n-k)*gap k n

theorem load_mono {a b : ℕ} (k : ℕ) (le : a≤b) : load k a ≤ load k b := by
  unfold load gap
  exact Nat.mul_le_mul (by omega) (by omega)

theorem price_test {k n : ℕ} (hk : 0<k) (far : 3*k<n) :
    Fixed k n 0 ↔ k*L k ≤ ratio k n*load k n := by
  rw [fixed_price hk far,sizeUnit,load,mul_assoc]

theorem automatic {k a n : ℕ} (hk : 0<k) (far : 3*k<n)
    (rich : k*L k ≤ load k a) (le : a≤n) : Fixed k n 0 :=
  (price_test hk far).mpr ((rich.trans (load_mono k le)).trans
    (Nat.le_mul_of_pos_left _ (ratio_pos (by omega))))

theorem end_test {k x y : ℕ} (hk : 0<k) (far : 3*k<x)
    (near : k*L k ≤ 2*load k x) (stop : k*L k ≤ load k y)
    (check : ∀ t, x < k*t → k*t < y → ratio k (k*t) ≠ 1)
    (n : ℕ) (later : x<n) : Fixed k n 0 := by
  rcases le_or_gt y n with enough|few
  · exact automatic hk (by omega) stop enough
  by_contra miss
  have pr := near.trans (Nat.mul_le_mul_left 2 (load_mono k later.le))
  rw [load,←mul_assoc] at pr
  obtain ⟨bad,⟨t,rfl⟩,_⟩ := rare hk (by omega) pr miss
  exact check t later few bad

theorem later_sixteen (n : ℕ) (l : 3136<n) : Fixed 16 n 0 := by
  have table : ∀ i : Fin 17, ratio 16 (16*(197+i.val))≠1 := by decide +kernel
  apply end_test (y:=3420) (by decide) (by decide) (by decide +kernel) (by decide +kernel) _ n l
  intro t lo hi
  have h := table ⟨t-197,by omega⟩
  simpa only [show 197+(t-197)=t by omega] using h

theorem later_seventeen (n : ℕ) (l : 14161<n) : Fixed 17 n 0 := by
  have table : ∀ i : Fin 17, ratio 17 (17*(834+i.val))≠1 := by decide +kernel
  apply end_test (y:=14458) (by decide) (by decide) (by decide +kernel) (by decide +kernel) _ n l
  intro t lo hi
  have h := table ⟨t-834,by omega⟩
  simpa only [show 834+(t-834)=t by omega] using h

theorem lower_corners :
    (¬Fixed 16 3136 0) ∧ (¬Fixed 17 14161 0) ∧
      ratio 16 3136=1 ∧ ratio 17 14161=1 ∧ 56^2=3136 ∧ 119^2=14161 := by
  rw [price_test (by decide : 0<16) (by decide : 3*16<3136),
    price_test (by decide : 0<17) (by decide : 3*17<14161)]
  decide +kernel

theorem sixteen_last :
    IsGreatest {n : ℕ | 3*16<n ∧ ¬Fixed 16 n 0} 3136 := by
  exact ⟨⟨by decide,lower_corners.1⟩,fun n h => le_of_not_gt fun e => h.2 (later_sixteen n e)⟩

theorem seventeen_last :
    IsGreatest {n : ℕ | 3*17<n ∧ ¬Fixed 17 n 0} 14161 := by
  exact ⟨⟨by decide,lower_corners.2.1⟩,fun n h => le_of_not_gt fun e => h.2 (later_seventeen n e)⟩

end Window.Amp
