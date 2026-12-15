import Shape

/-! Sufficiency. Adjacent outputs of a four-periodic rule either
coincide modulo the requested number everywhere or nowhere. -/
namespace PrimeWorkshop.Shape
open CleanPeaches.Residue

private theorem carry {xs ys : List ℕ} (same : summarize xs = summarize ys)
    {m a : ℕ} (all : ∀ x ∈ xs, x % m = a) : ∀ y ∈ ys, y % m = a := by
  rw [←agrees_iff,same] at all
  exact (agrees_iff ..).mp all

private theorem multiply (m a x y : ℕ)
    (h : x ≡ y [MOD m / Nat.gcd m a]) : a*x ≡ a*y [MOD m] := by
  let g := Nat.gcd m a
  have big : g*x ≡ g*y [MOD m] := by
    have k := h.mul_left' g
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left m a)] at k
  obtain ⟨c,hc⟩ := Nat.gcd_dvd_right m a
  have t := big.mul_left c
  change a = g*c at hc
  rw [hc,mul_comm g c,mul_assoc,mul_assoc]
  exact t

private theorem affine_carries {f : ℕ → ℕ} (frame : Affine f) {xs ys : List ℕ}
    (same : summarize xs = summarize ys) (ne : xs ≠ []) (m r : ℕ) (pos : 0 < m)
    (h : ∀ x ∈ xs, f x % m = r) : ∀ y ∈ ys, f y % m = r := by
  obtain ⟨a,b,rule⟩ := frame
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  have px := h x hx
  have common (j : ℕ) (hj : j ∈ xs) : j ≡ x [MOD m / Nat.gcd m a] := by
    have v : f j ≡ f x [MOD m] := (h j hj).trans px.symm
    rw [rule,rule] at v
    exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl b) v).cancel_left_div_gcd pos
  intro y hy
  have link : y ≡ x [MOD m / Nat.gcd m a] :=
    carry same (m:=m/Nat.gcd m a) (a:=x%(m/Nat.gcd m a)) common _ hy
  rw [←px,rule,rule]
  exact (multiply m a y x link).add_right b

theorem cycle {f : ℕ → ℕ} (h : ∀ n, f (n+4) = f n) (x : ℕ) : f x = f (x%4) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases low : x < 4
    · rw [Nat.mod_eq_of_lt low]
    have step := h (x-4)
    rw [Nat.sub_add_cancel (by omega)] at step
    exact step.trans ((ih (x-4) (by omega)).trans (congrArg f (by omega)))

private theorem across {f : ℕ → ℕ} (periodic : ∀ n, f (n+4) = f n)
    {d : ℕ} (step : ∀ n, gap (f n) (f (n+1)) = d) (x y : ℕ)
    (diff : x%2 ≠ y%2) : gap (f x) (f y) = d := by
  rw [cycle periodic x,cycle periodic y]
  have choice : x%4+1 = y%4 ∨ y%4+1 = x%4 ∨
      (x%4=3 ∧ y%4=0) ∨ (x%4=0 ∧ y%4=3) := by omega
  have rev (a b : ℕ) : gap a b = gap b a := Nat.add_comm ..
  rcases choice with h|h|⟨h,k⟩|⟨h,k⟩
  · rw [←h,step]
  · rw [rev,←h,step]
  · rw [h,k,←periodic 0]
    exact step 3
  · rw [rev,h,k,←periodic 0]
    exact step 3

private theorem four_carries {f : ℕ → ℕ} (frame : Four f) {xs ys : List ℕ}
    (same : summarize xs = summarize ys) (ne : xs ≠ []) (m r : ℕ)
    (h : ∀ x ∈ xs, f x % m = r) : ∀ y ∈ ys, f y % m = r := by
  obtain ⟨⟨d,step⟩,repeat4⟩ := frame
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  by_cases all : m ∣ d
  · have constant (n : ℕ) : f n % m = f 0 % m := by
      induction n with
      | zero => rfl
      | succ n ih =>
        exact ((gap_iff ..).mp (show m ∣ gap (f n) (f (n+1)) by rwa [step])).symm.trans ih
    intro y _
    exact (constant y).trans ((constant x).symm.trans (h x hx))
  have even (j : ℕ) (hj : j ∈ xs) : j%2 = x%2 := by
    by_contra diff
    apply all
    rw [←across repeat4 step j x diff,gap_iff,h j hj,h x hx]
  have transport (y j : ℕ) (hj : j ∈ xs) (e : y%4 = j%4) : f y % m = r := by
    rw [cycle repeat4 y,e,←cycle repeat4 j,h j hj]
  by_cases one : ∀ j ∈ xs, j%4 = x%4
  · exact fun y hy => transport y x hx (carry same one y hy)
  push Not at one
  obtain ⟨j,hj,both⟩ := one
  intro y hy
  have h1 := carry same even y hy
  have h2 := even j hj
  rcases (show y%4 = x%4 ∨ y%4 = j%4 by omega) with a|a
  · exact transport y x hx a
  · exact transport y j hj a

theorem classification (f : ℕ → ℕ) : Safe f ↔ Affine f ∨ Four f := by
  refine ⟨necessity,?_⟩
  intro frame xs ys same
  have transfer {xs ys : List ℕ} (eq : summarize xs = summarize ys) (m r : ℕ) (p : 0 < m) :
      forces (summarize (xs.map f)) m r → forces (summarize (ys.map f)) m r := by
    simp only [correct,ne_eq,List.map_eq_nil_iff,List.forall_mem_map]
    rintro ⟨ne,all⟩
    have ne' : ys ≠ [] := by
      rw [ne_eq,←no_rows,←eq,no_rows]
      exact ne
    refine ⟨ne',?_⟩
    rcases frame with h|h
    · exact affine_carries h eq ne m r p all
    · exact four_carries h eq ne m r all
  apply (all_moduli ..).mp
  refine ⟨?_,fun m p r => ⟨transfer same m r p,transfer same.symm m r p⟩⟩
  simp only [no_rows,List.map_eq_nil_iff]
  rw [←no_rows,←no_rows ys,same]

end PrimeWorkshop.Shape
