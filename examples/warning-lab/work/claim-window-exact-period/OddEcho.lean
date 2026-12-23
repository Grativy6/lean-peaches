import WholeTrace
namespace Window.Periods
open Window.K Window.Warning Window.Block

variable {m k D c n : ℕ}

theorem common_test (hd : 0<D) (k c : ℕ) :
    voice k D ∣ c ↔ D∣Nat.lcmUpto k*c := by
  let L := Nat.lcmUpto k
  let g := D.gcd L
  have a : g*voice k D=D := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have b : g*(L/g)=L := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have cop : Nat.Coprime (voice k D) (L/g) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hd)
  rw [←show g*voice k D ∣ g*((L/g)*c) ↔ D∣Nat.lcmUpto k*c by rw [a,←mul_assoc,b],
    Nat.mul_dvd_mul_iff_left (show 0<g from Nat.gcd_pos_of_pos_left _ hd)]
  exact ⟨fun h => dvd_mul_of_dvd_right h _,cop.dvd_of_dvd_mul_left⟩

theorem all_scalings (hk : 0<k) (c start : ℕ) :
    (∀ D>0, ∀ i<k, D∣c*gap (start+i) k D) ↔ Nat.lcmUpto k∣c := by
  constructor
  · intro h
    have e := (scale_iff hk (Nat.lcmUpto_pos k) start c).mp (h _ (Nat.lcmUpto_pos k))
    simpa using e
  · exact fun h D pos => (scale_iff hk pos _ _).mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) h)

theorem odd_guard (lo : 3≤k) (odd : Odd k) (hit : Extra n k) (start : ℕ) :
    shared start k (n+1)∣4 := by
  rw [block_gcd (by omega),common_test (by omega)]
  exact (optimal_odd k 4 lo odd).mpr (fun _ => dvd_refl _) n hit

theorem sharp_guard (lo : 3≤k) (odd : Odd k) (c start : ℕ) :
    (∀ n, Extra n k → shared start k (n+1)∣c) ↔
    ((∃ d, k+1=2^d) → 4∣c) := by
  rw [←optimal_odd k c lo odd]
  simp only [block_gcd (by omega : 0<k),common_test (Nat.succ_pos _)]

theorem lost_odd (lo : 3≤k) (odd : Odd k) (hit : Extra n k) (s m : ℕ)
    (same : Run m k (n+1) s k) : m∣4 := by
  have e := (at_shift (by omega : 0<k) _ _).mp ((window ..).mp same)
  have a := odd_guard lo odd hit s
  rw [block_gcd (by omega)] at a
  exact dvd_trans e a

theorem zero_cost (lo : 3≤k) (odd : Odd k) (missing : ¬∃d, k+1=2^d)
    (s n : ℕ) (hit : Extra n k) : shared s k (n+1)=1 := by
  exact Nat.eq_one_of_dvd_one ((sharp_guard lo odd 1 s).mpr (fun t => (missing t).elim) n hit)

theorem twenty_three : Extra 23 3 ∧ ∀ s, shared s 3 24=4 := by
  refine ⟨(power_iff _ _).mpr ⟨by decide,11,?_⟩,fun s => ?_⟩
  · rw [show ways 23 3=(along 23 3).2 by rw [along_exact]];decide +kernel
  · rw [block_gcd (by decide)];decide +kernel

end Window.Periods
