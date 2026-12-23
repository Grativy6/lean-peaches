import AllDepths
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {a b c d e h m n u v x y : ℕ}

def half (b : ℕ) := (b+1)/2

def Peak (u v c h : ℕ) :=
  HasDepth (val u v c) h ∧ 2^(half h)∣2*c+u ∧
    (h%2=0 → ¬2^(half h+1)∣2*c+u)

instance (u v c h : ℕ) : Decidable (Peak u v c h) := by
  unfold Peak HasDepth;infer_instance

theorem plus (x c u v : ℕ) :
    val u v (c+x)=val u v c + x*(x+(2*c+u)) := by unfold val;ring

theorem twice_exact (f : HasDepth a b) (g : HasDepth d b) : 2^(b+1)∣a+d := by
  obtain ⟨j,⟨x,rfl⟩,rfl⟩ := depth_form f
  obtain ⟨k,⟨y,rfl⟩,rfl⟩ := depth_form g
  refine ⟨x+y+1,?_⟩
  rw [pow_succ];ring

theorem plus_deep (f : HasDepth a b) (g : 2^(b+1) ∣ d) : HasDepth (a+d) b := by
  refine ⟨dvd_add f.1 (dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ b)) g),?_⟩
  exact fun e => f.2 ((Nat.dvd_add_left g).mp e)

theorem times_depth (f : HasDepth a b) (g : HasDepth d e) : HasDepth (a*d) (b+e) := by
  obtain ⟨j,oj,rfl⟩ := depth_form f
  obtain ⟨k,ok,rfl⟩ := depth_form g
  rw [mul_mul_mul_comm _ j,←pow_add]
  constructor
  · exact dvd_mul_right _ _
  rw [pow_succ,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos (b+e))]
  exact (Nat.not_even_iff_odd.mpr (oj.mul ok)) ∘ even_iff_two_dvd.mpr

theorem until_top (enough : 2^(half b)∣d) (x : ℕ) :
    2^b∣x*(x+d) ↔ 2^(half b)∣x := by
  constructor
  · intro h
    by_contra bad
    have nz : 0 < x := by
      by_contra! z;exact bad ((Nat.eq_zero_of_le_zero z).symm ▸ dvd_zero _)
    obtain ⟨a,p⟩ := depth_exists _ nz
    have l : a < half b := by
      by_contra! big;exact bad (dvd_trans (Nat.pow_dvd_pow _ big) p.1)
    have r := times_depth p (plus_deep p (dvd_trans (Nat.pow_dvd_pow _ l) enough))
    exact r.2 (dvd_trans (Nat.pow_dvd_pow 2 (by unfold half at l;omega)) h)
  · intro h
    apply dvd_trans (Nat.pow_dvd_pow _ (show b≤half b+half b by unfold half;omega))
    rw [pow_add];exact Nat.mul_dvd_mul h (dvd_add h enough)

theorem at_top (hi : 2^(half h) ∣ d)
    (par : h%2=0 → ¬2^(half h+1)∣d) (near : 2^(half h) ∣ x) :
    2^(h+1)∣x*(x+d) := by
  by_cases even : h%2=0
  · obtain ⟨r,R⟩ := near
    obtain ⟨s,odd,D⟩ := depth_form (show HasDepth d (half h) from ⟨hi,par even⟩)
    have extra : 2∣r*(r+s) := by
      rw [←even_iff_two_dvd,Nat.even_mul,Nat.even_iff,Nat.even_iff]
      have := Nat.odd_iff.mp odd;omega
    rw [R,D,←mul_add,mul_mul_mul_comm,←pow_add,show half h+half h=h by unfold half;omega,
        pow_succ]
    exact Nat.mul_dvd_mul_left _ extra
  · apply dvd_trans (Nat.pow_dvd_pow _ (show h+1≤half h+half h by unfold half;omega))
    rw [pow_add];exact Nat.mul_dvd_mul near (dvd_add near hi)

theorem Peak.right (p : Peak u v c h) (x b : ℕ) :
    2^b∣val u v (c+x) ↔ b≤h ∧ 2^(half b)∣x := by
  rw [plus]
  by_cases l : b≤h
  · rw [Nat.dvd_add_right (dvd_trans (Nat.pow_dvd_pow 2 l) p.1.1), and_iff_right l]
    exact until_top (dvd_trans (Nat.pow_dvd_pow _ (by unfold half;omega)) p.2.1) x
  · refine ⟨?_, fun a => (l a.1).elim⟩
    intro a
    have q := dvd_trans (Nat.pow_dvd_pow _ (by omega : h+1≤b)) a
    have r := dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ h)) q
    rw [Nat.dvd_add_right p.1.1,until_top p.2.1] at r
    exact ((plus_deep p.1 (at_top p.2.1 p.2.2 r)).2 q).elim

end Window.Spill
