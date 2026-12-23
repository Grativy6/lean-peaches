import Cutoff
namespace Window.Amp
open Finset

-- Remove the part of each modulus already shared with the common
-- multiplier. Everything left is coprime across the k+1 observations.
def piece (k n i : ℕ) := (n-i)/Nat.gcd (n-i) (L k)
def imprint (k n : ℕ) := ∏ i∈range (k+1), Nat.gcd (n-i) (L k)
def ratio (k n : ℕ) := k.factorial * L k / imprint k n

theorem distinct_parts {k n i j : ℕ} (far : k<n) (lt : i < j) (le : j≤k) :
    (piece k n i).Coprime (piece k n j) := by
  let d := Nat.gcd (n-i) (n-j)
  have u : d ∣ n-i := Nat.gcd_dvd_left _ _
  have v : d ∣ n-j := Nat.gcd_dvd_right _ _
  have w := Nat.dvd_sub u v
  rw [show n-i-(n-j)=j-i by omega] at w
  have h : d ∣ L k := dvd_trans w (covers k (j-i) (by omega) (by omega))
  have p := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left (n-j) (by omega : 0<n-i))
  exact (p.of_dvd_left (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd u h))).of_dvd_right
    (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd v h))

theorem all_parts {k n y : ℕ} (far : k<n) (h : ∀ i≤k, piece k n i ∣y) :
    (∏ i∈range (k+1), piece k n i) ∣ y := by
  suffices ∀ t≤k+1, (∏ i∈range t, piece k n i) ∣ y from this _ le_rfl
  intro t le
  induction t with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ]
    have cop : (∏ i∈range j, piece k n i).Coprime (piece k n j) :=
      Nat.Coprime.prod_left fun i m => distinct_parts far (mem_range.mp m) (by omega)
    exact cop.mul_dvd_of_dvd_of_dvd (ih (by omega)) (h _ (by omega))

theorem spacing_rule (k n y : ℕ) :
    spacing k n 0 ∣ y ↔ ∀ i≤k, piece k n i ∣ y := by
  rw [spacing,spacing_spec (show 0<L k from Nat.lcmUpto_pos k),common,across_rule,
    Nat.add_zero,Nat.add_zero]
  exact forall_congr' fun i => forall_congr' fun _ => (spacing_spec (show 0<L k from Nat.lcmUpto_pos k) _).symm

theorem independent {k n : ℕ} (far : k<n) :
    spacing k n 0=∏ i∈range (k+1), piece k n i := by
  apply Nat.dvd_antisymm
  · exact (spacing_rule _ _ _).mpr fun _ l => dvd_prod_of_mem _ (mem_range.mpr (by omega))
  · exact all_parts far ((spacing_rule _ _ _).mp (dvd_refl _))

theorem formed {k n : ℕ} (far : k<n) :
    imprint k n * spacing k n 0 = k.factorial*mass n k := by
  rw [independent far,imprint,←prod_mul_distrib]
  have h : (∏ i∈range (k+1), Nat.gcd (n-i) (L k) * piece k n i)=n.descFactorial (k+1) := by
    rw [Nat.descFactorial_eq_prod_range]
    exact prod_congr rfl (fun i _ => Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _))
  rw [h,Nat.descFactorial_succ,Nat.descFactorial_eq_factorial_mul_choose,mass,mul_left_comm]

theorem exact_ratio {k n : ℕ} (far : k<n) :
    L k*spacing k n 0 = mass n k*ratio k n := by
  have h : mass n k ∣ L k*spacing k n 0 := by
    have t : common k n 0 ∣ L k*spacing k n 0 :=
      (spacing_spec (Nat.lcmUpto_pos _) _).mp (dvd_refl _)
    exact common_mass n k _ far ((across_rule n k _).mp t)
  obtain ⟨w,eq⟩ := h
  have pos : 0<mass n k :=
    Nat.mul_pos (by omega : 0<n-k) (Nat.choose_pos far.le)
  have div : imprint k n*w = k.factorial*L k := by
    apply Nat.eq_of_mul_eq_mul_left pos
    calc
      _ = imprint k n*(mass n k*w) := by ring
      _ = imprint k n*(L k*spacing k n 0) := by rw [eq]
      _ = (imprint k n*spacing k n 0)*L k := by ring
      _ = _ := by rw [formed far];ring
  have positive : 0 < imprint k n := prod_pos fun _ _ => Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos k)
  rw [ratio,←div,Nat.mul_div_cancel_left _ positive,eq]

theorem rhythm {k n m : ℕ} (lo : k≤n) (hi : k≤m) (same : n ≡ m [MOD L k]) :
    ratio k n=ratio k m := by
  have eq : imprint k n=imprint k m := by
    apply prod_congr rfl
    intro i a
    have := mem_range.mp a
    exact (Nat.ModEq.sub (by omega : i≤n) (by omega : i≤m) same (Nat.ModEq.refl _)).gcd_eq
  rw [ratio,ratio,eq]

end Window.Amp
