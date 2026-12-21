import Maximin

/- Exact reachability conditional on a *given* table. To pay for a
   change d+1 gaps later while keeping the same unit, each old pattern
   must already own 2^d copies. This is both necessary and sufficient. -/
noncomputable section
namespace Credits
open Pattern Flow Reserve Units Moving Report Earned
variable {w v : Rates} {d N D n : ℕ}

theorem pay (h : Law w) {x : ℝ} (last : x ≤ w (N+d+1) (N+d+1)) :
    ∀ i, i≤N → w (N+d+1) i + (2:ℝ)^d*x ≤ w N i := by
  induction d generalizing N with
  | zero =>
    intro i l
    rw [pow_zero,one_mul]
    exact (add_le_add le_rfl last).trans_eq (Flow.split h N i l).symm
  | succ d ih =>
    intro i l
    rw [show N+(d+1) = N+1+d by omega] at last ⊢
    have old := ih (N:=N+1) last i (by omega)
    have fresh := ih (N:=N+1) last (N+1) le_rfl
    rw [pow_succ]
    linarith only [old,fresh,Flow.split h N i l,h.nonneg (N+1+d+1) (N+1) (by omega)]

theorem unit {w : Rates} (count : counted w n D) {i} (l : i≤n) (live : 0<w n i) :
    1/(D:ℝ) ≤ w n i := by
  have pos : 0 < (D:ℝ) := by exact_mod_cast count.1
  obtain ⟨u,e⟩ := count.2 i l
  rw [div_le_iff₀' pos,e]
  have g : (0:ℝ)<u := e ▸ mul_pos pos live
  have a : 1≤u := by exact_mod_cast g
  exact_mod_cast a

/-- The new table is explicit at the paid event. Old rows retain
    their unused amounts. Intervening new rows have emptied. -/
theorem build (h : Law w) {x : ℝ} (ok : available w N ((2:ℝ)^d*x)) :
    ∃ v, same w v N ∧ v (N+d+1) (N+d+1)=x ∧
      (∀ i, i≤N → v (N+d+1) i = w N i - (2:ℝ)^d*x) ∧
      (∀ i, N<i → i≤N+d → v (N+d+1) i=0) := by
  let c := (2:ℝ)^d*x
  let g := Gradual.run w N c
  have gs : same w g N := Gradual.legal h ok
  have part (i : ℕ) (l : i≤N+d) :
      g (N+d) i = (if i≤N then w N i-c else 0) + x := by
    unfold g
    rw [Gradual.value (Nat.le_add_right _ _) i l,Nat.add_sub_cancel_left]
    have z : c*fair d=x := by
      unfold c
      rw [mul_right_comm,Flow.inverse,one_mul]
    rw [z]
  have a : available g (N+d) x := by
    refine ⟨nonneg_of_mul_nonneg_right ok.1 (by positivity : (0:ℝ)<2^d),?_⟩
    intro i l
    rw [part i l]
    refine le_add_of_nonneg_left ?_
    split
    · exact sub_nonneg.mpr (ok.2 i (by assumption))
    exact le_rfl
  let v := once g (N+d) x
  have tail : same g v (N+d) := once_law gs.1 a
  refine ⟨v,⟨tail.1,fun k l i q =>
    (tail.2 _ (l.trans (Nat.le_add_right _ _)) _ q).trans (gs.2 k l i q)⟩,?_,?_,?_⟩
  · simp [v,once]
  · intro i l
    have u : i≤N+d := by omega
    simp [v,once,u,part i u,l,c]
  intro i p l
  simp [v,once,l,part i l,p.not_ge]

theorem counted_build (a : Law w) (past : counted w N D)
    (ok : ∀ i, i≤N → (2:ℝ)^d ≤ D*w N i) :
    ∃ v, same w v N ∧ counted v (N+d+1) D ∧
      v (N+d+1) (N+d+1)=1/D ∧
      (∀ i, i≤N → D * v (N+d+1) i = D*w N i - (2:ℝ)^d) := by
  have p : 0<(D:ℝ) := by exact_mod_cast past.1
  have eq : (D:ℝ) * (2^d * (1/(D:ℝ))) = 2^d := by field_simp
  have valid : available w N ((2:ℝ)^d*(1/D)) := by
    refine ⟨by positivity,?_⟩
    intro i l
    exact (mul_le_mul_iff_right₀ p).mp (eq.trans_le (ok i l))
  obtain ⟨v,h,m,new,mid⟩ := build a valid
  have rows (i) (l : i≤N) : D * v (N+d+1) i = D*w N i - (2:ℝ)^d := by
    rw [new i l,mul_sub,eq]
  refine ⟨v,h,⟨past.1,?_⟩,m,rows⟩
  intro i l
  by_cases old : i≤N
  · obtain ⟨b,e⟩ := past.2 i old
    have x : (2:ℕ)^d ≤ b := by exact_mod_cast (ok i old).trans_eq e
    exact ⟨b-2^d,by rw [rows i old,e,Nat.cast_sub x,Nat.cast_pow,Nat.cast_ofNat]⟩
  rcases eq_or_lt_of_le l with e|le
  · exact ⟨1,by rw [e,m,Nat.cast_one,mul_one_div_cancel p.ne']⟩
  exact ⟨0,by rw [mid i (by omega) (by omega),mul_zero,Nat.cast_zero]⟩

end Credits
