import Arrival

noncomputable section
namespace Stripes.Full
open Polynomial Window.K Window.Settling Window.Roots Window.Rung Window.Samples
open Window.Slots Window.Block

/-- On a live branch the count remembers all b additional bits,
    in both directions and for every pair of inputs. -/
theorem same_bits {k x y : ℕ} {s : Seed} (hk : 0 < k) (h : Live k s)
    (fx : Fits k s x) (fy : Fits k s y) (b : ℕ) :
    ways x k ≡ ways y k [MOD 2^(s.v+b)] ↔
      x ≡ y [MOD 2^(k.log2+s.a+b)] := by
  obtain ⟨u,rfl⟩ := index_of h fx
  obtain ⟨v,rfl⟩ := index_of h fy
  change reading k k.log2 s.a s.r u ≡ reading k k.log2 s.a s.r v [MOD 2^(s.v+b)] ↔ _
  rw [h.smooth.precision (Window.Binary.top _ hk).2 u v b,pow_add 2 (k.log2+s.a)]
  constructor
  · intro e
    exact (e.mul_left' (step k s)).add_left _
  · intro e
    exact Nat.ModEq.mul_left_cancel' (Nat.two_pow_pos _).ne'
      (Nat.ModEq.add_left_cancel' _ e)

/-- Clear exactly the factorial cost when using a natural truncation of a root.
    This is the per-word form of the approximation used in the workshop's Cells. -/
theorem count_at_word {k n p : ℕ} {z : D} (root : z ∈ places k)
    (cost : HasDepth k.factorial p) (b : ℕ) (rem : view (p+b) (n:D) = view (p+b) z) :
    2^b ∣ ways n k := by
  classical
  have zero : (binaryPolynomial k).eval z = 0 :=
    (mem_roots (binary_monic k).ne_zero).mp (Multiset.mem_toFinset.mp root)
  have same : view (p+b) ((binaryPolynomial k).eval (n:D)) = view (p+b) 0 := by
    rw [←eval_map_apply,rem,eval_map_apply,zero]
  rw [eval_nat,cleared_at,map_zero,view_dvd] at same
  have e := strip_factor (q:=b) (n:=ways n k) (y:=0) cost (by simpa using same)
  exact Nat.modEq_zero_iff_dvd.mp e.symm

theorem word {k : ℕ} {z : D} (root : z ∈ places k) (b d : ℕ) :
    ∃ n : ℕ, 2^b ∣ ways n k ∧ view d (n:D) = view d z := by
  obtain ⟨p,h⟩ := depth_exists _ (Nat.factorial_pos k)
  let q := p+(b+d)
  let n := (view q z).val
  have exactWord : view q (n:D) = view q z := by
    rw [map_natCast];exact ZMod.natCast_zmod_val _
  exact ⟨n,dvd_trans (pow_dvd_pow _ (Nat.le_add_right b d))
    (count_at_word root h (b+d) exactWord),coarsen (by unfold q;omega) exactWord⟩

/-- A sharp distance law. A natural row on a branch agrees with the
    root for exactly as many extra input bits as its count has extra zeros. -/
theorem distance {k : ℕ} {s : Seed} {z : D} (hk : 0 < k) (h : Live k s)
    (root : z ∈ places k) (base : view (k.log2+s.a) z = view (k.log2+s.a) (s.r:D))
    {n : ℕ} (match0 : Fits k s n) (b : ℕ) :
    view (k.log2+s.a+b) z = view (k.log2+s.a+b) (n:D) ↔ 2^(s.v+b) ∣ ways n k := by
  obtain ⟨x,dv,e⟩ := word root (s.v+b) (k.log2+s.a+b)
  have fit : Fits k s x := by
    have ne := (coarsen (Nat.le_add_right _ b) e).trans base
    rw [map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff] at ne
    exact ne
  rw [← e,map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff,
    ← same_bits hk h fit match0 b]
  have dx := Nat.modEq_zero_iff_dvd.mpr dv
  exact ⟨fun q => Nat.modEq_zero_iff_dvd.mp (q.symm.trans dx),
         fun d => dx.trans (Nat.modEq_zero_iff_dvd.mpr d).symm⟩

end Stripes.Full
