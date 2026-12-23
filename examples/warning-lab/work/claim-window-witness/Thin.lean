import NearMiss
import Lengths

namespace Window.Witness
open Window.K Window.Block Window.Slots Window.Warning

def tooMany (m n : ℕ) :=
  ∃ d, 2^d ∣ ways n (2^m) ∧ Pass (2^m) (2^m/2) n.log2 (m+d)

theorem dyadic_floor {m u d : ℕ} (hm : 2≤m)
    (p : Pass (2^m) (2^m/2) u (m+d)) : (2^m/2+1)*u≤d := by
  have f := floor_test p
  have pos : 2≤2^m := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤m)
  have e : 2*(2^m/2)=2^m := by
    have h := Nat.pow_dvd_pow 2 (by omega : 1≤m)
    exact Nat.mul_div_cancel' h
  rw [e, Nat.mul_comm _ (2^m),Nat.mul_assoc,Nat.mul_lt_mul_left (by omega : 0<2^m)] at f
  have big : m≤entry (2^m) := by
    rw [entry,Window.Roots.perStep,Nat.log2_two_pow];omega
  have g := Nat.le_mul_of_pos_left (3+entry (2^m)) (by omega : 0<2^m/2+1)
  rw [Nat.add_assoc u,Nat.mul_add] at f
  omega

theorem end_once {m x d y : ℕ} (hm : 2≤m) (pos : 0<x)
    (adm : 2^d ∣ ways x (2^m)) (p : Pass (2^m) (2^m/2) x.log2 (m+d))
    (same : x%2^m=y%2^m) (lo : d≤y.log2)
    (large : cutoff (2^m) (2^m/2) x.log2 (m+d)≤y.log2) :
    ¬tooMany m y := by
  rintro ⟨b,dv,ok⟩
  have e := dyadic_floor hm ok
  have f := Nat.le_mul_of_pos_left y.log2 (by omega : 0<2^m/2+1)
  have congruent := shared_low same adm (dvd_trans (Nat.pow_dvd_pow _ (by omega : d≤b)) dv)
  have supply := count_rich (dvd_trans (Nat.pow_dvd_pow _ e) dv)
  obtain ⟨_,size,roots⟩ := binary_roots m
  have high := Nat.pow_le_pow_right (by decide : 0<2) hm
  exact impossible (by omega : 3≤2^m) size roots pos supply congruent
    (all_later p _ large)

theorem thin (m : ℕ) (hm : 2≤m) :
    Set.Finite {n : ℕ | tooMany m n} := by
  have each (i : Fin (2^m)) : Set.Finite {n : ℕ | (tooMany m n ∧ n%2^m=i.val)} := by
    by_cases ex : ∃ x : ℕ, 0<x ∧ tooMany m x ∧ x%2^m=i.val
    · obtain ⟨x,px,⟨d,dv,p⟩,hx⟩ := ex
      let V := max d (cutoff (2^m) (2^m/2) x.log2 (m+d))
      apply (Set.finite_Iio (2^V)).subset
      rintro y ⟨h,e⟩
      change y < 2^V
      by_contra! ge
      have le := (Nat.le_log2 ((Nat.two_pow_pos V).trans_le ge).ne').mpr ge
      exact end_once hm px dv p (hx.trans e.symm) (max_le_iff.mp le).1 (max_le_iff.mp le).2 h
    · apply (Set.finite_Iic (0:ℕ)).subset
      intro n hn
      exact le_of_not_gt (fun lt => ex ⟨n,lt,hn⟩)
  apply (Set.finite_iUnion each).subset
  intro n h
  exact Set.mem_iUnion.mpr ⟨⟨n%2^m,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,h,rfl⟩

theorem sqrt16 (u d : ℕ) :
    Pass 16 8 u (4+d) ↔ 9*u+3884+Nat.sqrt (71604*u+15108444) < d := by
  rw [square_price]
  let s := 71604*u+15108444
  have x : left 16 8 u = 144*(u+211) := by
    change 9*16*(u+3+13*16)=_
    ring
  have y : right 16 8=144*221 := by decide +kernel
  have rad : 4*(144*(u+211))*(144*221) = 16^2*s := by unfold s;ring
  rw [x,y,squareCost,rad]
  have h : (16^2*s).sqrt/16=s.sqrt := by
    have e (i : ℕ) : i ≤ (16^2*s).sqrt/16 ↔ i ≤ s.sqrt := by
      rw [Nat.le_div_iff_mul_le (by decide : 0<16),Nat.le_sqrt,Nat.le_sqrt]
      rw [show i*16*(i*16)=16^2*(i*i) by ring,mul_le_mul_iff_right₀ (by decide : 0<(16:ℕ)^2)]
    exact Nat.le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)
  change _ ↔ 9*u+3884+s.sqrt<d
  omega

theorem rare16 :
    Set.Finite {n : ℕ | 9*n.log2+3884+Nat.sqrt (71604*n.log2+15108444) <
      (ways n 16).trailingZeros} := by
  apply (thin 4 (by decide)).subset
  intro n h
  exact ⟨_,(true_depth (positive n 16)).1,(sqrt16 _ _).mpr h⟩

end Window.Witness
