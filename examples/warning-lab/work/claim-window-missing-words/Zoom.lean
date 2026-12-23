import RootWindow

namespace Window.Missing
open Finset Polynomial Window.K Window.Roots Window.Settling Window.Block Stripes.Phase
noncomputable section
open scoped Classical

-- Keep L places at the root while paying q places for its derivative.
-- Taking 2L places of the count is unnecessary when L is large.
theorem precise {n L q : ℕ} {P : ℤ[X]} (wide : q≤L)
    (v : (2:ℤ)^(q+L) ∣ P.eval (n:ℤ))
    (s : ¬(2:ℤ)^q ∣ P.derivative.eval (n:ℤ)) :
    ∃ z : D, aeval z P=0 ∧ view L z=view L (n:D) := by
  let b (j : ℕ) := ((2:ℕ):ℝ)^(-(j:ℤ))
  have p (j : ℕ) : 0<b j := by unfold b;positivity
  have ev (F : ℤ[X]) : aeval (n:D) F=((F.eval (n:ℤ):ℤ):D) := by
    rw [aeval_def,←eval_map];simp
  have slim : ‖aeval (n:D) P‖ ≤ b L*b q := by
    have u := (norm_dvd _ _).mpr v
    rw [Nat.cast_add,neg_add,zpow_add₀ (by positivity : ((2:ℕ):ℝ)≠0)] at u
    rw [ev,mul_comm]
    exact u
  have large : b q < ‖aeval (n:D) P.derivative‖ := by
    rw [ev]
    exact lt_of_not_ge (fun h => s ((norm_dvd _ _).mp h))
  have side : b L≤b q :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have yes : ‖aeval (n:D) P‖ < ‖aeval (n:D) P.derivative‖^2 := by
    rw [sq]
    exact slim.trans_lt ((mul_le_mul_of_nonneg_right side (p q).le).trans_lt
      (mul_self_lt_mul_self (p q).le large))
  obtain ⟨z,root,dst,_,_⟩ := hensels_lemma yes
  have near : ‖z-(n:D)‖≤b L := by
    apply le_of_mul_le_mul_right _ ((p q).trans large)
    rw [←distance_eq root dst]
    exact slim.trans (mul_le_mul_of_nonneg_left large.le (p L).le)
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow (p:=2) _ L).mp near
  rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero] at h
  exact ⟨z,root,h⟩

def cost (k L : ℕ) := horizon k+max (horizon k) L-fee k

theorem stabilize {k L d : ℕ} (hk : 0<k) (paid : cost k L≤d) (N : ℕ) :
    support k L d N=locations k L := by
  apply Finset.Subset.antisymm _ (read_back _ _)
  intro a mem
  obtain ⟨n,_,h,rfl⟩ := support_iff.mp mem
  let j := max (horizon k) L
  have price : horizon k+j≤fee k+d := by unfold cost at paid;unfold j;omega
  have high : (2:ℤ)^(horizon k+j) ∣ (cleared k).eval (n:ℤ) := by
    rw [cleared_at]
    exact_mod_cast dvd_trans (Nat.pow_dvd_pow 2 price) ((clearing _ _ _).mpr h)
  have deriv := slope_cost hk (dvd_trans (pow_dvd_pow _ (Nat.le_add_right _ _)) high)
  obtain ⟨z,r,eq⟩ := precise (le_max_left _ _) high deriv
  have e := coarsen (le_max_right _ _) eq
  exact mem_image.mpr ⟨z,(places_iff _ _).mpr r,by rw [e,map_natCast,ZMod.val_natCast]⟩

theorem separate_wide {k L : ℕ} (long : horizon k≤L) :
    Set.InjOn (fun z : D => (view L z).val) (places k) := by
  intro x px y py h
  exact separates k px py (congrArg ZMod.val (coarsen long (ZMod.val_injective _ h)))

theorem count_roots {k L d : ℕ} (hk : 0<k) (long : horizon k≤L)
    (paid : cost k L≤d) (N : ℕ) : (support k L d N).card=(places k).card := by
  rw [stabilize hk paid,locations,card_image_iff.mpr (separate_wide long)]

theorem on_time {k d : ℕ} (hk : 0<k) (paid : cost k (horizon k)≤d) (N : ℕ) :
    support k (horizon k) d N=candidateWords k (horizon k) := by
  rw [stabilize hk paid,exact_words hk]
  rfl

end
end Window.Missing
