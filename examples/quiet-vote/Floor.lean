import Reserve

/- The floor forced by a finite ledger. These statements use only
   the supplied weights. A guarantee must hold at every later time
   under every extension with exactly the same observed past. -/
noncomputable section
namespace Floor
open Pattern Flow FollowUp Settlement Reserve

variable {w v : Rates} {N j H r : ℕ} {x : ℝ}

def forces (w : Rates) (N : ℕ) (x : ℝ) :=
  ∀ v, same w v N → ∀ H, N≤H → x≤held v N H

def forcesAt (w : Rates) (N r : ℕ) (x : ℝ) :=
  ∀ v, same w v N → ∀ H, N≤H → x≤observe v H r

theorem total_floor (h : Law w) (m : light w N j) :
    forces w N x ↔ x ≤ 1 - 2^N*w N j := by
  constructor
  · intro f
    have p := can_release h m
    have g := f _ (once_law h p) (N+1) (by omega)
    rwa [once_at h p (by omega)] at g
  intro l v e H later
  obtain ⟨c,a,_,p⟩ := withdraw e later
  rw [p]
  exact l.trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (a.2 j m.1) (by positivity)) _)

theorem row_floor (h : Law w) (m : light w N j) (l : r≤N) :
    forcesAt w N r x ↔ x ≤ (size r:ℝ)*(w N r-w N j) := by
  constructor
  · intro f
    have p := can_release h m
    have g := f _ (once_law h p) (N+1) (by omega)
    simpa [observe,once,l] using g
  intro b v e H later
  obtain ⟨c,a,u,_⟩ := withdraw e later
  rw [observe,u _ l]
  exact b.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (a.2 j m.1) _) (size_pos _).le)

/-- An observed gap between just two per-pattern weights is a
    necessary and sufficient certificate for the quiet row. -/
theorem receipt (h : Law w) (N : ℕ) (x : ℝ) :
    forcesAt w N 0 x ↔ ∃ j, j≤N ∧ x + w N j ≤ w N 0 := by
  obtain ⟨j,m⟩ := light_exists w N
  rw [row_floor h m (Nat.zero_le _),size,Nat.cast_one,one_mul]
  constructor
  · intro q
    exact ⟨j,m.1,by linarith⟩
  rintro ⟨i,l,p⟩
  linarith [m.2 i l]

theorem total_receipt (h : Law w) (N : ℕ) (x : ℝ) :
    forces w N x ↔ ∃ j, j≤N ∧ x + (2:ℝ)^N*w N j ≤ 1 := by
  obtain ⟨j,m⟩ := light_exists w N
  rw [total_floor h m]
  constructor
  · intro q
    exact ⟨j,m.1,by linarith⟩
  rintro ⟨i,l,p⟩
  have q := mul_le_mul_of_nonneg_left (m.2 i l) (show 0≤(2:ℝ)^N by positivity)
  linarith

theorem fair_none (N : ℕ) (x : ℝ) :
    forces (fun n _ => fair n) N x ↔ x≤0 := by
  have m : light (fun n _ => fair n) N 0 := ⟨by omega,fun _ _ => le_rfl⟩
  rw [total_floor fair_law m,Flow.inverse,sub_self]

/-- Unconditional uniqueness is impossible even with full support.
    For each x below one, the first completed gap can certify exactly
    x in the quiet row and x overall. -/
theorem every_value {x : ℝ} (l : 0≤x) (u : x<1) {N} (p : 1≤N) :
    ∃ w, Law w ∧ positive w ∧ ∀ y,
      (forces w N y ↔ y≤x) ∧ (forcesAt w N 0 y ↔ y≤x) := by
  let w := Parking.blend 0 x
  have h : Law w := Parking.legal 0 l u.le
  have b : w N 1 = (1-x)*fair N := by simp [w,Parking.blend,stop]
  have q : w N 0 = (1-x)*fair N+x := by simp [w,Parking.blend,stop,size]
  have m : light w N 1 := by
    refine ⟨p,?_⟩
    intro i _
    rw [b]
    by_cases z : i=0
    · rw [z,q]
      linarith
    simp [w,Parking.blend,stop,z]
  refine ⟨w,h,fun _ _ t => Parking.full _ l u t,?_⟩
  intro y
  rw [total_floor h m,row_floor h m (Nat.zero_le N),q,b,size,Nat.cast_one,one_mul]
  rw [mul_left_comm ((2:ℝ)^N) (1-x),Flow.inverse]
  constructor <;> constructor <;> intro <;> linarith

end Floor
