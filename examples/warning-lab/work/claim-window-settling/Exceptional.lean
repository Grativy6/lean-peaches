import Readout
namespace Window.Settling
open Polynomial Finset

noncomputable section

def Exceptional (k : ℕ) (z : D) : Prop :=
  ∃ x : D, (binaryPolynomial k).eval x = (k.factorial:D)*z ∧
    (binaryPolynomial k).derivative.eval x = 0

def region (k : ℕ) (z : D) (b : ℕ) : Set D :=
  {x | view b ((binaryPolynomial k).eval x) = view b ((k.factorial:D)*z) ∧
    view b ((binaryPolynomial k).derivative.eval x) = view b 0}

theorem near_iff {z : D} {y : ℕ → ℕ} (r : Reports z y) (k b n : ℕ) :
    Near k (y b) b n ↔ (n:D) ∈ region k z b := by
  have cast (a : ℤ) : (2:ℤ)^b ∣ a ↔ view b (a:D) = 0 := by
    rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat]
  rw [Near,cast,cast]
  simp only [region,Set.mem_ofPred_eq,eval_nat,eval_slope,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,map_sub,map_mul,map_natCast,sub_eq_zero,map_zero,r b]

theorem near_point {k : ℕ} {z : D} {y : ℕ → ℕ} (r : Reports z y) (h : Critical k y) :
    Exceptional k z := by
  have step (b : ℕ) : region k z (b+1) ⊆ region k z b := by
    intro x hx
    exact ⟨coarsen (Nat.le_succ b) hx.1,coarsen (Nat.le_succ b) hx.2⟩
  have occupied (b : ℕ) : (region k z b).Nonempty := by
    obtain ⟨n,v⟩ := h b
    exact ⟨n,(near_iff r _ _ _).mp v⟩
  have closed (b : ℕ) : IsClosed (region k z b) :=
    (visible (binaryPolynomial k).continuous (↑k.factorial*z) b).inter
      (visible (binaryPolynomial k).derivative.continuous 0 b)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (region k z) step occupied (closed 0).isCompact closed
  have each (i : ℕ) : x ∈ region k z i := Set.mem_iInter.mp hx i
  exact ⟨x,PadicInt.ext_of_toZModPow.mp fun i => (each i).1,
    PadicInt.ext_of_toZModPow.mp fun i => (each i).2⟩

theorem point_near {k : ℕ} {z : D} {y : ℕ → ℕ} (r : Reports z y) (h : Exceptional k z) :
    Critical k y := by
  obtain ⟨x,hx,dx⟩ := h
  intro b
  let n := (view b x).val
  have same : view b (n:D) = view b x := by
    rw [map_natCast]
    exact ZMod.natCast_zmod_val _
  have through (f : D[X]) : view b (f.eval (n:D)) = view b (f.eval x) := by
    rw [←eval_map_apply,←eval_map_apply,same]
  exact ⟨n,(near_iff r _ _ _).mpr ⟨(through _).trans (congrArg _ hx),
    (through _).trans (congrArg _ dx)⟩⟩

theorem exceptional_iff {k : ℕ} {z : D} {y : ℕ → ℕ} (hk : 0<k) (r : Reports z y) :
    Exceptional k z ↔ ¬Fixed k y :=
  (show Exceptional k z ↔ Critical k y from ⟨point_near r,near_point r⟩).trans
    (critical_iff hk r.compatible)

theorem exceptional_count (k : ℕ) (hk : 0<k) (s : Finset D)
    (all : ∀ z ∈ s, Exceptional k z) : s.card ≤ k-1 := by
  classical
  let f := binaryPolynomial k
  have deg : f.natDegree = k :=
    ((cleared_degree k).1.natDegree_map _).trans (cleared_degree k).2
  have nz : f.derivative ≠ 0 := by
    rw [Ne,derivative_eq_zero,deg]
    omega
  have witnesses (z : D) :
      ∃ x : D, z ∈ s → f.eval x = (k.factorial:D)*z ∧ f.derivative.eval x = 0 := by
    by_cases h : z ∈ s
    · obtain ⟨x,hx⟩ := all _ h
      exact ⟨x,fun _ => hx⟩
    · exact ⟨0,fun a => (h a).elim⟩
  choose u hu using witnesses
  have cap := Multiset.toFinset_card_le (m:=f.derivative.roots)
  apply le_trans _ (cap.trans (f.derivative.card_roots'.trans (by rw [natDegree_derivative,deg])))
  apply Finset.card_le_card_of_injOn u
  · intro z hz
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (hu z hz).2)
  · intro z hz w hw e
    apply mul_left_cancel₀ (show (k.factorial:D) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k)
    exact (hu z hz).1.symm.trans ((congrArg (fun x => f.eval x) e).trans (hu w hw).1)

end
end Window.Settling
