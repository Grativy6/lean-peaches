import clients.ResiduePairMoment
import clients.TurnPrice

/-! # A sign-sensitive forecast from pairwise periods

For f(k) = (Σ c_d (1−r_d(k)))(r_a(k)−r_b(k)), express the product as a
difference of squares. The tail proof can then retain each term's own period. -/

namespace CleanPeaches.Turn
open Finset ResiduePairMoment
open PeriodicTail (width)

/-- The center of the remaining sum is mean/K; the absolute radius is
spread/(K*(K+1)). HasSum rules out treating a divergent series as zero. -/
def Tracks (s : Price) (f : ℕ → ℚ) : Prop :=
  ∀ K : ℕ, 0 < K → ∃ e : ℝ, HasSum (fun i : ℕ ↦ (f (K+i) : ℝ)*width (K+i)) e ∧
    |e - (s.mean : ℝ)/K| ≤ (s.spread : ℝ)/((K : ℝ)*(K+1))

private theorem tracks_zero : Tracks ⟨0,0⟩ (fun _ ↦ 0) := by
  intro K _
  exact ⟨0, by simp, by simp⟩

private theorem tracks_add {s t : Price} {f g : ℕ → ℚ} (hf : Tracks s f) (hg : Tracks t g) :
    Tracks (s.add t) (fun k ↦ f k+g k) := by
  intro K hK
  obtain ⟨x,hx,bx⟩ := hf K hK
  obtain ⟨y,hy,by'⟩ := hg K hK
  refine ⟨x+y,by simpa only [Rat.cast_add,add_mul] using hx.add hy,?_⟩
  simp only [Price.add,Rat.cast_add,add_div]
  rw [show x+y-((s.mean : ℝ)/K+(t.mean : ℝ)/K) = (x-(s.mean : ℝ)/K)+(y-(t.mean : ℝ)/K) by ring]
  exact (abs_add_le ..).trans (add_le_add bx by')

private theorem tracks_scale {s : Price} {f : ℕ → ℚ} (hf : Tracks s f) (c : ℚ) :
    Tracks (s.scale c) (fun k ↦ c*f k) := by
  intro K hK
  obtain ⟨x,hx,bound⟩ := hf K hK
  refine ⟨c*x,by simpa only [Rat.cast_mul,mul_assoc] using hx.mul_left (c : ℝ),?_⟩
  simp only [Price.scale, ← abs_eq_max_neg, Rat.cast_mul, Rat.cast_abs, mul_div_assoc]
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left bound (abs_nonneg _)

private theorem tracks_sub {s t : Price} {f g : ℕ → ℚ} (hf : Tracks s f) (hg : Tracks t g) :
    Tracks (s.sub t) (fun k ↦ f k - g k) := by
  simpa only [Price.sub,neg_one_mul,sub_eq_add_neg] using tracks_add hf (tracks_scale hg (-1))

private theorem pair_tracks {d j : ℕ} (hd : 0 < d) (hj : 0 < j) :
    Tracks (pairPrice d j) (squareAt d j) := by
  intro K hK
  obtain ⟨hs,h⟩ := weighted_tail hd hj hK
  refine ⟨∑' i : ℕ, (weightedAt d j (K+i) : ℝ),?_,?_⟩
  · simpa only [weightedAt,width,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,
      Rat.cast_one,mul_one_div] using hs.hasSum
  · simpa only [pairPrice,Rat.cast_mul,Rat.cast_natCast] using h

private def anchorAt (d k : ℕ) : ℚ := (1-residue d k)^2

private theorem anchor_sum (d : ℕ) : ∑ i ∈ range d, ((1 : ℚ)-i)^2 = (d : ℚ)*(anchorPrice d).mean := by
  unfold anchorPrice
  induction d with
  | zero => simp
  | succ d ih => rw [sum_range_succ,ih]; push_cast; ring

private theorem anchor_phase {d : ℕ} (s : ℕ) : ∑ i ∈ range d, anchorAt d (s+i) = (d : ℚ)*(anchorPrice d).mean := by
  induction s with
  | zero =>
    rw [←anchor_sum]
    apply sum_congr rfl
    intro i hi
    simp only [anchorAt,Nat.zero_add,residue,Nat.mod_eq_of_lt (mem_range.mp hi)]
  | succ s ih =>
    have h := (sum_range_succ (fun i ↦ anchorAt d (s+i)) d).symm.trans
      (sum_range_succ' (fun i ↦ anchorAt d (s+i)) d)
    have periodic : anchorAt d (s+d) = anchorAt d s := by simp [anchorAt,residue]
    simp only [Nat.add_zero,periodic] at h
    rw [← ih]
    simpa only [Nat.succ_add,Nat.add_succ] using (add_right_cancel h).symm

private theorem anchor_tracks {d : ℕ} (hd : 0 < d) : Tracks (anchorPrice d) (anchorAt d) := by
  have mass (s : ℕ) : ∑ i ∈ range d, (anchorAt d (s+i) : ℝ) = (d : ℝ)*((anchorPrice d).mean : ℝ) :=
    by exact_mod_cast anchor_phase (d := d) s
  intro K hK
  have cap := PeriodicTail.enclosure hd hK
    (fun k ↦ Rat.cast_nonneg.mpr (show 0 ≤ anchorAt d k from sq_nonneg _)) mass
  exact ⟨_,cap.1.hasSum,by simpa only [anchorPrice,width,Rat.cast_mul,Rat.cast_natCast,
    mul_one_div] using cap.2⟩

private def component (a b k : ℕ) : Weights → ℚ
  | [] => 0
  | (d,c)::rest => c*(squareAt d a k-squareAt d b k) + component a b k rest

private theorem tracks_components {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (cs : Weights)
    (labels : ∀ v ∈ cs, 0 < v.1) : Tracks (pairPart a b cs) (fun k ↦ component a b k cs) := by
  induction cs with
  | nil => exact tracks_zero
  | cons z rest ih =>
    obtain ⟨d,c⟩ := z
    have hd : 0 < d := labels (d,c) List.mem_cons_self
    exact tracks_add (tracks_scale (tracks_sub (pair_tracks hd ha) (pair_tracks hd hb)) c)
      (ih (fun z hz ↦ labels z (List.mem_cons_of_mem _ hz)))

/-- Pointwise polarization. Shared anchor terms use the sum of signed coefficients. -/
private theorem polarization (a b k : ℕ) (cs : Weights) :
    errorAt k cs * turn a b k =
      (1/2)*(weightSum cs*(anchorAt b k-anchorAt a k)+component a b k cs) := by
  induction cs with
  | nil => simp [errorAt,weightSum,component]
  | cons z rest ih =>
    obtain ⟨d,c⟩ := z
    simp only [errorAt,weightSum,component,add_mul] at ⊢
    rw [ih]
    unfold turn anchorAt squareAt residue
    ring

/-- The signed tail forecast. Only periods of two labels occur, even when the entire
row's common period is much larger than the address being inspected. -/
theorem signed_tail {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (cs : Weights)
    (labels : ∀ v ∈ cs, 0 < v.1) :
    Tracks (price a b cs) (fun k ↦ errorAt k cs * turn a b k) := by
  simp_rw [polarization a b _ cs]
  exact tracks_scale (tracks_add (tracks_scale (tracks_sub (anchor_tracks hb) (anchor_tracks ha))
    (weightSum cs)) (tracks_components ha hb cs labels)) (1/2)

private theorem repeat_sum {f : ℕ → ℚ} {P L : ℕ} {M : ℚ} (period : P ∣ L)
    (counts : ∀ s, ∑ i ∈ range P, f (s+i) = (P : ℚ)*M) :
    ∑ k ∈ range L, f k = (L : ℚ)*M := by
  obtain ⟨m,rfl⟩ := period
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,sum_range_add,ih,counts]; push_cast; ring

/-- Over any common period the forecast mean is the actual arithmetic average.
The formula evaluates it without enumerating that period. -/
theorem period_mean {a b L : ℕ} (ha : 0 < a) (hb : 0 < b) (pa : a ∣ L) (pb : b ∣ L)
    (cs : Weights) (labels : ∀ v ∈ cs, 0 < v.1 ∧ v.1 ∣ L) :
    ∑ k ∈ range L, errorAt k cs * turn a b k = (L : ℚ)*(price a b cs).mean := by
  have pieces (ws : Weights) (ok : ∀ v ∈ ws, 0 < v.1 ∧ v.1 ∣ L) :
      ∑ k ∈ range L, component a b k ws = (L : ℚ)*(pairPart a b ws).mean := by
    induction ws with
    | nil => simp [component,pairPart]
    | cons z rest ih =>
      obtain ⟨d,c⟩ := z
      obtain ⟨hd,pd⟩ := ok (d,c) List.mem_cons_self
      have h₁ := repeat_sum (Nat.lcm_dvd pd pa) (phase_sum hd ha)
      have h₂ := repeat_sum (Nat.lcm_dvd pd pb) (phase_sum hd hb)
      simp only [component,pairPart,Price.add,Price.sub,Price.scale,pairPrice,
        sum_add_distrib,←mul_sum,sum_sub_distrib]
      rw [h₁,h₂,ih (fun v hv ↦ ok v (List.mem_cons_of_mem _ hv))]
      ring
  have ancA := repeat_sum pa (anchor_phase (d := a))
  have ancB := repeat_sum pb (anchor_phase (d := b))
  simp_rw [polarization]
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_sub_distrib,ancA,ancB,pieces cs labels]
  simp only [price,Price.add,Price.sub,Price.scale]
  ring

end CleanPeaches.Turn
