import FiniteCriterion

namespace Stripes.Phase
open Polynomial Window.Roots Window.Settling Window.K Window.Block Finset

/-- A finite reading with no polynomial evaluation or symbolic factorization.
    At depth q the candidate inputs run through 2q bits. Keep only q bits
    of each success and de-duplicate those words. -/
def candidateWords (k q : ℕ) : Finset ℕ :=
  ((range (2^(q+q))).filter (fun n => 2^(q+q) ∣ k.factorial * ways n k)).image (fun n => n%2^q)

noncomputable section
open scoped Classical

theorem inside_disk {P : ℤ[X]} (ne : P ≠ 0) {z : D} (root : z ∈ points P)
    {a q : ℕ} (low : view q z = view q (a:D)) :
    ∃ x ∈ points (onDisk a q P), z = (a:D)+2^q*x := by
  have mem : z-(a:D) ∈ RingHom.ker (view q) := by
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    exact low
  rw [view,PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at mem
  obtain ⟨x,e⟩ := mem
  have eq : z=(a:D)+2^q*x := sub_eq_iff_eq_add'.mp (by simpa using e)
  refine ⟨x,?_,eq⟩
  rw [points,Multiset.mem_toFinset,mem_roots (mapped_ne ne),IsRoot,eq] at root
  rw [points,Multiset.mem_toFinset,mem_roots (mapped_ne (disk_nonzero ne _ _)),
    IsRoot,onDisk,map_comp,eval_comp]
  simpa [up] using root

theorem separates (k : ℕ) :
    Set.InjOn (fun z : D => (view (horizon k) z).val) (places k) := by
  intro z hz y hy eq
  let q := horizon k
  let a := (view q z).val
  have lt : a < 2^q := ZMod.val_lt _
  have same : view q y = view q z := ZMod.val_injective _ eq.symm
  have low : view q z = view q (a:D) := by rw [map_natCast];exact (ZMod.natCast_zmod_val _).symm
  have ne := (cleared_degree k).1.ne_zero
  obtain ⟨x,hx,zx⟩ := inside_disk ne hz low
  obtain ⟨t,ht,yt⟩ := inside_disk ne hy (same.trans low)
  have unique := card_le_one.mp ((count_bound _).trans (thin_by_horizon k a lt)) x hx t ht
  rw [zx,yt,unique]

theorem exact_words {k : ℕ} (hk : 0 < k) :
    candidateWords k (horizon k) =
      (places k).image (fun z => (view (horizon k) z).val) := by
  let q := horizon k
  ext b
  constructor
  · intro mem
    obtain ⟨n,h,rfl⟩ := mem_image.mp mem
    have weight : 2^(q+q) ∣ k.factorial * ways n k := (mem_filter.mp h).2
    have value : (2:ℤ)^(q+q) ∣ (cleared k).eval (n:ℤ) := by
      rw [cleared_at]
      exact_mod_cast weight
    have slope : ¬ (2:ℤ)^q ∣ (cleared k).derivative.eval (n:ℤ) := by
      intro bad
      have near : Near k 0 q n := by
        refine ⟨?_,bad⟩
        rw [Nat.cast_zero,mul_zero,sub_zero]
        exact dvd_trans (pow_dvd_pow _ (by omega : q ≤ q+q)) value
      have d := near_divides hk near
      rw [cast_twos] at d
      exact (true_depth (Int.natAbs_pos.mpr (nonzero_test k))).2 d
    obtain ⟨z,root,eq⟩ := nearby (x:=n) value slope
    refine mem_image.mpr ⟨z,(places_iff _ _).mpr root,?_⟩
    change (view q z).val=n%2^q
    rw [eq,map_natCast,ZMod.val_natCast]
  · intro mem
    obtain ⟨z,hz,rfl⟩ := mem_image.mp mem
    let n := (view (q+q) z).val
    have atN : view (q+q) (n:D) = view (q+q) z := by rw [map_natCast];exact ZMod.natCast_zmod_val _
    have root : (binaryPolynomial k).eval z = 0 :=
      (mem_roots (binary_monic k).ne_zero).mp (Multiset.mem_toFinset.mp hz)
    have high : view (q+q) ((binaryPolynomial k).eval (n:D)) = 0 := by
      rw [←eval_map_apply,atN,eval_map_apply,root,map_zero]
    rw [eval_nat,view_dvd,cleared_at] at high
    have weight : 2^(q+q) ∣ k.factorial * ways n k := by exact_mod_cast high
    refine mem_image.mpr ⟨n,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),weight⟩,?_⟩
    have low := coarsen (Nat.le_add_right _ q) atN
    rw [map_natCast] at low
    change n%2^q=(view q z).val
    rw [← low,ZMod.val_natCast]

theorem word_count {k : ℕ} (hk : 0 < k) :
    (candidateWords k (horizon k)).card=(places k).card := by
  rw [exact_words hk,card_image_iff.mpr (separates k)]

end
end Stripes.Phase
