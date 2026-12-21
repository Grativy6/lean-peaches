import Moving

/- No single last-change row can be excused from the no-stop condition.
   Half the mass may follow a selected permanent stop, with the other
   half keeping every finite pattern possible. -/
noncomputable section
namespace Parking
open Pattern Flow Moving Settlement

def blend (j : ℕ) (x : ℝ) : Rates :=
  fun n r => (1-x)*fair n + x*stop j n r

theorem legal (j : ℕ) {x : ℝ} (lo : 0≤x) (hi : x≤1) : Law (blend j x) := by
  have w := Settlement.legal j
  refine ⟨?_,?_,(transport _).mpr ?_⟩
  · rw [blend,w.start,show fair 0=1 by simp [fair]]
    ring
  · intro n r p
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hi) (pos n).le)
      (mul_nonneg lo (w.nonneg n r p))
  · intro n r p
    unfold blend
    rw [Flow.split w n r p,← half n]
    ring

theorem full (j : ℕ) {x : ℝ} (lo : 0≤x) (hi : x<1) {n r} (l : r≤n) :
    0 < blend j x n r :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hi) (pos n))
    (mul_nonneg lo ((Settlement.legal j).nonneg n r l))

theorem floor (j : ℕ) {x : ℝ} (hi : x≤1)
    {n} (l : j≤n) : x ≤ observe (blend j x) n j := by
  have p := size_pos j
  have z := mul_nonneg p.le (mul_nonneg (sub_nonneg.mpr hi) (pos n).le)
  rw [observe,blend,stop,ite_eq_right (not_lt.mpr l),ite_eq_left rfl,mul_add,
      mul_left_comm (size j:ℝ) x,mul_inv_cancel₀ p.ne',mul_one]
  exact le_add_of_nonneg_left z

theorem rest (j : ℕ) {x : ℝ} (lo : 0≤x) {r} (ne : r≠j) :
    fades (blend j x) r := by
  intro ε q
  obtain ⟨n,l,h⟩ := small (max r j) q
  refine ⟨n,by omega,?_⟩
  rw [blend,stop,ite_eq_right (by omega),ite_eq_right ne,mul_zero,add_zero]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (pos n).le (by linarith)) h

theorem sharp (j : ℕ) :
    ∃ w : Rates, Law w ∧ (∀ n r, r≤n → 0<w n r) ∧
      (∀ r, r≠j → fades w r) ∧ ¬ fades w j := by
  refine ⟨blend j (1/2),legal j (by norm_num) (by norm_num),
    fun _ _ l => full j (by norm_num) (by norm_num) l,
    fun _ e => rest j (by norm_num) e,?_⟩
  intro f
  obtain ⟨n,l,h⟩ := (whole_row.mp f) (1/2) (by norm_num)
  exact (not_lt_of_ge (floor j (x:=1/2) (by norm_num) l)) h

/-- In a recording that may end in silence, give all positive rows
    the no-stop condition. Then just one free weight remains. -/
theorem quiet_only {w : Rates} (h : Law w) (seen : ∀ r, 0<r → fades w r) :
    ∃ x : ℝ, 0≤x ∧ x≤1 ∧ ∀ n r, r≤n → w n r=blend 0 x n r := by
  let x := w 1 0 - w 1 1
  have a := least h (seen 1 (by omega)) (m:=1) (s:=0) (by omega) (by omega)
  have b := Flow.split h 0 0 (by omega)
  rw [h.start] at b
  have c := h.nonneg 1 1 (by omega)
  have lo : 0≤x := sub_nonneg.mpr a
  have hi : x≤1 := by unfold x;linarith
  have g := legal 0 lo hi
  refine ⟨x,lo,hi,?_⟩
  intro n r l
  by_cases z : n=0
  · subst n
    rw [show r=0 by omega,h.start,g.start]
  have diff : w n 0 - w n 1 = x := invariant h (m:=1) (by omega) (by omega) (by omega)
  have eq : ∀ i, 0<i → i≤n → w n i=w n 1 :=
    fun i p q => tie h (seen i p) (seen 1 (by omega)) q (by omega)
  have match1 : w n 1 = blend 0 x n 1 := by
    clear l
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases u : n=0
      · subst n
        simp [blend,stop,fair,x]
        linarith
      have prev : w n 1 = blend 0 x n 1 := by
        exact ih (by omega)
          (invariant h (m:=1) (by omega) (by omega) (by omega))
          (fun i p q => tie h (seen i p) (seen 1 (by omega)) q (by omega))
      have ew := Flow.split h n 1 (by omega)
      rw [eq (n+1) (by omega) le_rfl] at ew
      have eg := Flow.split g n 1 (by omega)
      have eb : blend 0 x (n+1) (n+1) = blend 0 x (n+1) 1 := by simp [blend,stop]
      rw [eb] at eg
      linarith
  by_cases v : r=0
  · subst r
    rw [match1] at diff
    simp [blend,stop,size] at diff ⊢
    linarith
  rw [eq r (by omega) l,match1]
  simp [blend,stop,v]

end Parking
