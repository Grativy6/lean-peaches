import ThreeClocks

namespace Window.Delay

-- An active clock can compare a candidate with a known complete row.
-- At a synchronized step every active remainder advances by one and
-- the set of applicable clocks stays fixed.
def Together (k n m : ℕ) :=
  (n+1)%m=n%m+1 ∧ (n%m≤k ↔ (n+1)%m≤k)

theorem step_iff {k n m : ℕ} (lo : k≤n) (large : k<m) :
    Together k n m ↔ ¬m ∣ n+1 ∧ ¬m ∣ n-k := by
  have last : n%m=k ↔ m ∣ n-k := by
    rw [←Nat.modEq_iff_dvd' lo]
    change _ ↔ k%m=n%m
    rw [Nat.mod_eq_of_lt large,eq_comm]
  have upper : n%m+1 ≤ m := Nat.mod_lt n (by omega)
  have next : (n+1)%m=(n%m+1)%m := (Nat.mod_modEq n m).symm.add_right 1
  rw [Together,←last,←Nat.modEq_zero_iff_dvd]
  change _ ↔ (¬ (n+1)%m=0%m) ∧ _
  rw [Nat.zero_mod]
  rcases upper.eq_or_lt with full|fit
  · rw [next,full,Nat.mod_self]
    omega
  · rw [next,Nat.mod_eq_of_lt fit]
    omega

def Twin (k n : ℕ) := k≤n ∧ ∃ t : ℕ, (n+1)*(n-k) ∣ k.factorial^t

theorem twin_view {k n : ℕ} (adj : Twin k n) {x : Clock} (ok : Valid k x)
    (nontrivial : x.modulus≠1) : Together k n x.modulus := by
  obtain ⟨lo,t,d⟩ := adj
  have pos : 0<x.modulus := Nat.pos_of_ne_zero fun e =>
    by have h := ok.2.1;rw [e,Nat.coprime_zero_left] at h;omega
  have large : k<x.modulus := lt_of_not_ge fun h =>
    nontrivial (ok.2.2.eq_one_of_dvd (Nat.dvd_factorial pos h))
  have ne : ¬x.modulus ∣ (n+1)*(n-k) :=
    fun h => nontrivial ((ok.2.2.pow_right t).eq_one_of_dvd (dvd_trans h d))
  exact (step_iff lo large).mpr
    ⟨fun h => ne (dvd_mul_of_dvd_left h _),fun h => ne (dvd_mul_of_dvd_right h _)⟩

theorem unit_period {a : Clock} {k : ℕ} (ok : Valid k a) (h : a.modulus=1) :
    a.period=1 := by
  have u := ok.1
  rw [h] at u
  have := u.1
  by_contra bad
  have e := u.2.2 ⟨1,by omega⟩ (by simp [Nat.ModEq])
  contradiction

theorem simultaneous_step {k n : ℕ} (adj : Twin k n) {a b : Clock}
    (x : Valid k a) (y : Valid k b) :
    disagrees k n a b = disagrees k (n+1) a b := by
  by_cases u : a.modulus=1
  · simp [disagrees,unit_period x u]
  by_cases v : b.modulus=1
  · simp [disagrees,unit_period y v]
  obtain ⟨ra,ma⟩ := twin_view adj x u
  obtain ⟨rb,mb⟩ := twin_view adj y v
  apply Bool.eq_iff_iff.mpr
  simp only [disagrees,decide_eq_true_eq,←ma,←mb]
  rw [ra,rb]
  have eq : n%a.modulus ≡ n%b.modulus [MOD a.period.gcd b.period] ↔
      n%a.modulus+1 ≡ n%b.modulus+1 [MOD a.period.gcd b.period] :=
    ⟨fun h => h.add_right 1,(Nat.ModEq.refl 1).add_right_cancel⟩
  exact and_congr_right fun _ => and_congr_right fun _ => not_congr eq

theorem same_conflicts {k n : ℕ} (adj : Twin k n) {cs : List Clock}
    (ok : Checked k cs) : reject k n cs=reject k (n+1) cs := by
  apply Bool.eq_iff_iff.mpr
  simp only [reject,List.any_eq_true]
  exact exists_congr fun _ => and_congr_right fun a => exists_congr fun _ =>
    and_congr_right fun b => by rw [simultaneous_step adj (ok _ a) (ok _ b)]

theorem beside {cs : List Clock} (ok : Checked 17 cs) :
    reject 17 142 cs=reject 17 143 cs ∧ reject 17 38 cs=reject 17 39 cs := by
  exact ⟨same_conflicts (n:=142) ⟨by decide,1,by decide⟩ ok,
    same_conflicts (n:=38) ⟨by decide,1,by decide⟩ ok⟩

end Window.Delay
