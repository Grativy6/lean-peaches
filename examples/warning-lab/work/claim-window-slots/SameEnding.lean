import TwoScales

namespace Window.Slots
open Window.K Window.Warning Window.Rung Window.Difference Window.Settling Finset

theorem at_hit {k n b : ℕ} (hit : Extra n k) (le : b+cost k ≤ k*n.log2) :
    2^b ∣ ways n k := by
  obtain ⟨lt,j,hj⟩ := (power_iff _ _).mp hit
  have g := (Nat.pow_le_pow_left (Nat.log2_self_le (by omega : n≠0)) k).trans
    (growth n k (by have := lower_half _ _ hit;omega))
  rw [←Nat.pow_mul,hj,←Nat.pow_add,Nat.mul_comm n.log2] at g
  have c := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp g
  rw [hj]
  exact Nat.pow_dvd_pow _ (by omega)

theorem matching {k x y b : ℕ} {s : Seed} (hk : 0<k) (h : Live k s)
    (fx : Fits k s x) (fy : Fits k s y)
    (same : ways x k ≡ ways y k [MOD 2^(s.v+b)]) : x ≡ y [MOD 2^b] := by
  obtain ⟨u,rfl⟩ := index_of h fx
  obtain ⟨v,rfl⟩ := index_of h fy
  have agree := (h.smooth.precision (Window.Binary.top _ hk).2 u v b).mp same
  exact ((agree.mul_left' (step k s)).of_dvd (Nat.dvd_mul_left _ _)).add_left _

theorem logarithms {k x y : ℕ} (hx : Extra x k) (le : x≤y) : x.log2≤y.log2 := by
  have := (power_iff _ _).mp hx
  exact (Nat.le_log2 (by omega : y≠0)).mpr
    ((Nat.log2_self_le (by omega : x≠0)).trans le)

theorem same_prefix {k x y B : ℕ} {s : Seed} (hk : 0<k) (h : Live k s)
    (low : s.v≤B) (fee : cost k + B ≤ x.log2)
    (le : x≤y) (hx : Extra x k) (hy : Extra y k)
    (fx : Fits k s x) (fy : Fits k s y) : x ≡ y [MOD 2^((k-1)*x.log2)] := by
  have e : (k-1)*x.log2+x.log2=k*x.log2 := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
  have small : s.v+(k-1)*x.log2+cost k ≤ k*x.log2 := by omega
  have big := small.trans (Nat.mul_le_mul_left k (logarithms hx le))
  exact matching hk h fx fy ((Nat.modEq_zero_iff_dvd.mpr (at_hit hx small)).trans
    (Nat.modEq_zero_iff_dvd.mpr (at_hit hy big)).symm)

theorem jump {k x y B : ℕ} {s : Seed} (hk : 0<k) (h : Live k s)
    (low : s.v≤B) (fee : cost k + B ≤ x.log2)
    (lt : x<y) (hx : Extra x k) (hy : Extra y k)
    (fx : Fits k s x) (fy : Fits k s y) : (k-1)*x.log2 ≤ y.log2 := by
  have d := (Nat.modEq_iff_dvd' lt.le).mp (same_prefix hk h low fee lt.le hx hy fx fy)
  exact (Nat.le_log2 (by omega : y≠0)).mpr
    ((Nat.le_of_dvd (by omega : 0<y-x) d).trans (Nat.sub_le _ _))

theorem triple {k x y z B : ℕ} {s : Seed} {R : Finset D}
    (hk : 16≤k) (full : R.card=k) (zeros : Zeros (cleared k) R)
    (h : Live k s) (low : s.v≤B) (pay : Paid k B x.log2)
    (xy : x<y) (yz : y<z) (hx : Extra x k) (hy : Extra y k) (hz : Extra z k)
    (fx : Fits k s x) (fy : Fits k s y) (fz : Fits k s z) : False := by
  have pk : 0<k := by omega
  have lower := jump pk h low pay.fee xy hx hy fx fy
  have upper := jump pk h low (pay.fee.trans (logarithms hx xy.le)) yz hy hz fy fz
  have e := same_prefix pk h low pay.fee (xy.trans yz).le hx hz fx fz
  rw [Nat.modEq_iff_dvd] at e
  exact no_far_pair hk full zeros hx hz pay (by exact_mod_cast e)
    ((Nat.mul_le_mul_left (k-1) lower).trans upper)

end Window.Slots
