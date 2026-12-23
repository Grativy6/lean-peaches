import Collection
namespace Window.Rung
open Window.K Window.Warning Window.Census Window.Samples

def edge (k : ℕ) (s : Seed) (j : ℕ) := step k (lift k s j)

theorem edge_eq (k : ℕ) (s : Seed) (j : ℕ) :
    edge k s j = 2^(k.log2+s.a+precision j) := by rw [edge,step_eq,step,stride,←pow_add]

theorem edge_step (k : ℕ) (s : Seed) (j : ℕ) :
    edge k s (j+1) * step k s = 4*edge k s j^2 := by
  rw [edge_eq,edge_eq,step,stride,precision_next,←pow_add,←pow_mul,
    show 4 = (2:ℕ)^2 by decide,←pow_add]
  congr 1
  omega

theorem large (n k : ℕ) (hk : 2 ≤ k) : n*n < 2*ways n k := by
  have pair : 2*choose n 2 + n = n*n := by
    have x := adjacent n 0
    have y := adjacent n 1
    have e : choose n 0 = 1 := by rw [choose]
    grind
  have cost : n*n < 2*ways n 2 := by
    rw [increment n 1,one_count]
    change n*n < 2*(n+1+choose n 2)
    omega
  have mono (d : ℕ) (lo : 2 ≤ d) : ways n 2 ≤ ways n d := by
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases e : d+1=2
      · rw [e]
      rw [increment n d]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)
  exact cost.trans_le (Nat.mul_le_mul_left _ (mono k hk))

theorem next_bits {k n j : ℕ} {s : Seed} (hk : 2 ≤ k)
    (h : Live k s) (lo : edge k s j ≤ n) (hit : Extra n k) :
    2^(s.v+precision (j+1)) ∣ ways n k := by
  obtain ⟨_,b,hb⟩ := (power_iff _ _).mp hit
  have lt := lt_of_le_of_lt (Nat.mul_le_mul lo lo) (large n k hk)
  rw [hb,edge_eq,←pow_add,←pow_succ'] at lt
  have le := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
  have pos : 1 ≤ k.log2 := (Nat.le_log2 (by omega : k≠0)).mpr hk
  have v := h.smooth.1
  rw [hb,precision_next]
  exact Nat.pow_dvd_pow _ (by omega)

theorem row_forced {k n j : ℕ} {s : Seed} (hk : 2 ≤ k) (h : Live k s)
    (base : Fits k s n) (lo : edge k s j ≤ n) (hi : n < edge k s (j+1))
    (hit : Extra n k) : n=(lift k s (j+1)).r := by
  have e := (reconstruct h (by omega) base (j+1)).mp (next_bits hk h lo hit)
  exact (Nat.mod_eq_of_lt hi).symm.trans e

theorem enters (n k : ℕ) (s : Seed) : ∃ j, n < edge k s j := by
  have big (j : ℕ) : j ≤ precision j := by
    induction j with
    | zero => simp
    | succ j ih => rw [precision_next];omega
  refine ⟨n.log2+1,?_⟩
  rw [edge_eq]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) ((big _).trans (Nat.le_add_left _ _)))

theorem occurs_before {n k : ℕ} {s : Seed} (hk : 2 ≤ k)
    (h : Live k s) (base : Fits k s n) (hit : Extra n k)
    (J : ℕ) (upper : n < edge k s J) : ∃ j ≤ J, n=(lift k s j).r := by
  have e := enters n k s
  let j := Nat.find e
  have hi : n < edge k s j := Nat.find_spec e
  refine ⟨j,Nat.find_min' e upper,?_⟩
  by_cases eq : j=0
  · rw [eq] at hi ⊢
    exact base.eq_of_lt_of_lt hi h.small
  · have lo : edge k s (j-1) ≤ n := le_of_not_gt
      (Nat.find_min e (show j-1 < j by omega))
    rw [←Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr eq)] at hi ⊢
    exact row_forced hk h base lo hi hit

theorem occurs {n k : ℕ} {s : Seed} (hk : 2 ≤ k)
    (h : Live k s) (base : Fits k s n) (hit : Extra n k) :
    ∃ j, n=(lift k s j).r := by
  obtain ⟨J,high⟩ := enters n k s
  obtain ⟨j,_,e⟩ := occurs_before hk h base hit J high
  exact ⟨j,e⟩

theorem all_hits {k B c n : ℕ} (hk : 2 ≤ k) (ok : forest k B 0 = some c)
    (hit : Extra n k) (high : 2^B ∣ ways n k) :
    ∃ s ∈ seeds k B, ∃ j, n=(lift k s j).r := by
  obtain ⟨ready,_,cover⟩ := complete (by omega : 0<k) ok
  obtain ⟨s,mem,fit⟩ := cover n high
  exact ⟨s,mem,occurs hk (ready _ mem).1 fit hit⟩

theorem later_or_small {k B c n : ℕ} (hk : 2 ≤ k) (ok : forest k B 0 = some c)
    (hit : Extra n k) :
    ways n k < 2^B ∨ ∃ s ∈ seeds k B, ∃ j, n=(lift k s j).r := by
  by_cases low : ways n k < 2^B
  · exact Or.inl low
  right
  apply all_hits hk ok hit
  obtain ⟨_,b,hb⟩ := (power_iff _ _).mp hit
  rw [hb] at low ⊢
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (not_lt.mp low))

end Window.Rung
