import LastPiece
noncomputable section
namespace Window.Many
open Finset Window.High Window.Block Window.K Window.Warning

variable {u t a x y : ℕ}

theorem height_sum (t : ℕ) (a x : ℕ) :
    highWave (t+2) (t+1) x a =
     highWave (t+2) t x (2*a) + chunk (t+2) a (2^(t+1)) x * highWave (t+2) t x (2*a+1) :=
  more_wave (t+2) t x a

theorem height_four (p : 1≤t) (ox : Odd x) (a : ℕ) :
    (2:R)^(2*t+2) ∣ highWave (t+2) (t+1) x a := by
  obtain ⟨c,C⟩ := coeff_at_odd p (2*a) ox
  obtain ⟨b,B⟩ := coeff_at_odd p (2*a+1) ox
  have h : 2^(t+1)<(2:ℕ)^(t+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨d,D⟩ := (unit_chunk (by omega) h a).1 x
  obtain ⟨j,J⟩ := phase_even t
  obtain ⟨i,I⟩ := Block.One.ofOdd ox
  refine ⟨c+b+(i+j)+d*(j+i+2*b),?_⟩
  rw [height_sum,C,B,eq_add_of_sub_eq D,J,I,pow_add]
  ring

theorem whole_high (lo : 3≤u) (a : ℕ) (ox : Odd x) :
    (2:R)^(2*u-2)∣whole u a x := by
  apply dvd_mul_of_dvd_right
  let t := u-2
  rw [show 2*u-2=2*t+2 by unfold t;omega,show u-1=t+1 by unfold t;omega,
      show u=t+2 by unfold t;omega]
  exact height_four (by unfold t;omega) ox a

theorem whole_shift (lo : 3≤u) (a : ℕ) (ox : Odd x) (oy : Odd y) :
    (2:R)^(2*u-3)*((x:R)-y)∣whole u a x-whole u a y := by
  obtain ⟨f,_,F⟩ := wave_response u (u-1) (by omega)
  obtain ⟨g,_,G⟩ := F x y (.inr (even_pair ox oy))
  have E := G a
  rw [show u+(u-1)-2=2*u-3 by omega] at E
  have e : (2:R)^(2*u-3) ∣ highWave u (u-1) y a := by
    let t := u-2
    have h := height_four (by unfold t;omega : 1≤t) oy a
    rw [show t+2=u by unfold t;omega, show t+1=u-1 by unfold t;omega] at h
    exact dvd_trans (pow_dvd_pow _ (by unfold t;omega)) h
  have v := dvd_trans (dvd_mul_left ((x:R)-y) 2)
    ((unit_skip (by omega : 1≤u) a).2 x y)
  rw [whole,whole,show skipped u a x*highWave u (u-1) x a - skipped u a y*highWave u (u-1) y a =
      skipped u a x*(highWave u (u-1) x a-highWave u (u-1) y a) +
      highWave u (u-1) y a*(skipped u a x-skipped u a y) by ring]
  exact dvd_add (dvd_mul_of_dvd_right ⟨_,E⟩ _) (mul_dvd_mul e v)

end Window.Many
