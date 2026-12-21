import ClosingRule

/- Count at a single specified report. Later probabilities may be
   refined. A positive change at any later time has a sharp price. -/
noncomputable section
namespace StayOpen
open Pattern Flow Moving Units TwoEnds Settlement ClosingRule
open Finset

def possible (w : Rates) (H : ℕ) := ∃ u, H≤u ∧ 0<w (u+1) (u+1)

def full (w : Rates) (H : ℕ) := ∀ r, r≤H → 0<w H r

variable {H t D : ℕ} {w : Rates}

theorem necessary (h : Law w) (g : possible w H) : full w H := by
  obtain ⟨u,l,e⟩ := g
  intro r p
  have s := Flow.split h u r (p.trans l)
  have v := h.nonneg (u+1) r (by omega)
  have q := decreases h p l
  linarith

theorem least (p : present w t D) (live : full w (t+1)) :
    (2:ℕ)^(t+1)≤D := by
  obtain ⟨j,m⟩ := Reserve.light_exists w (t+1)
  obtain ⟨a,b,r,u,_⟩ := Units.division p.1 m p.2.1
  have z := TwoEnds.unit p m.1 (live _ m.1)
  rw [r] at z
  have f : 1 ≤ a := by exact_mod_cast z
  have h := Nat.mul_le_mul_left (2^(t+1)) f
  rw [Nat.mul_one] at h
  omega

theorem fair_table (t : ℕ) :
    present (fun n _ => fair n) t (2^(t+1)) := by
  refine ⟨fair_law,⟨by positivity,?_⟩,pos _,pos _⟩
  intro r _
  exact ⟨1,by simpa using Flow.inverse (t+1)⟩

theorem rigid (p : present w t (2^(t+1))) (all : full w (t+1)) (a : ℕ) (l : a≤t+1) :
    w (t+1) a = fair (t+1) := by
  have each : ∀ i, i≤t+1 → fair (t+1) ≤ w (t+1) i := by
    intro i r
    have v := TwoEnds.unit p r (all _ r)
    rw [Nat.cast_pow,Nat.cast_ofNat,← Flow.inverse (t+1)] at v
    exact le_of_mul_le_mul_left v (by positivity)
  apply le_antisymm _ (each a l)
  by_contra! high
  let base := fun i => (size i:ℝ)*fair (t+1)
  let now := fun i => (size i:ℝ)*w (t+1) i
  have z : ∑ i ∈ range (t+1+1), base i < ∑ i ∈ range (t+1+1), now i := by
    refine sum_lt_sum ?_ ⟨a,mem_range.mpr (by omega),?_⟩
    · intro i m
      exact mul_le_mul_of_nonneg_left (each i (Nat.le_of_lt_succ (mem_range.mp m)))
        (size_pos i).le
    exact mul_lt_mul_of_pos_left high (size_pos a)
  change mass (fun n _ => fair n) (t+1) < mass w (t+1) at z
  rw [total_one fair_law,total_one p.1] at z
  exact lt_irrefl _ z

/-- If any continuation can afford a future change, a fair
    population suffices for an arbitrarily long future. -/
theorem exact_cost (t : ℕ) :
    (∀ w D, present w t D → possible w (t+1) → 2^(t+1) ≤ D) ∧
    (∃ w, present w t (2^(t+1)) ∧ ∀ h, 0<w h h) :=
  ⟨fun _ _ p q => least p (necessary p.1 q),
    ⟨fun n _ => fair n,fair_table t,fun i => pos i⟩⟩

theorem same_snapshot (t : ℕ) :
    ∃ u v : Rates, present u t (2^(t+1)) ∧ present v t (2^(t+1)) ∧
       (∀ n, n≤t+1 → ∀ r, r≤n → u n r=v n r) ∧
       stops u (t+2) ∧ (∀ n, 0<v n n) := by
  let u := stop (t+2)
  have past : ∀ n, n≤t+1 → ∀ r, r≤n → u n r=fair n := by
    intro n l r _
    exact ite_eq_left (by omega : n<t+2)
  have h : present u t (2^(t+1)) := by
    refine ⟨Settlement.legal _,⟨by positivity,?_⟩,?_,?_⟩
    · intro r l
      refine ⟨1,?_⟩
      rw [past _ le_rfl _ l]
      simpa using Flow.inverse (t+1)
    · rw [past _ le_rfl _ (by omega)]
      exact pos _
    rw [past _ le_rfl _ le_rfl]
    exact pos _
  refine ⟨u,fun n _ => fair n,h,fair_table t,past,⟨by omega,?_,?_⟩,fun n => pos n⟩
  · simpa [u,stop] using (size_pos (t+2))
  intro n l
  simp [u,stop,show ¬n+1<t+2 by omega,show n≠t+1 by omega]

theorem nineteen {w t D} (p : candidate 16 w t D) (q : possible w (t+1)) :
    524288≤D := by
  have l := First.nineteen.2 (t+1) p.1
  exact Nat.le_trans (Nat.pow_le_pow_right (n:=2) (by decide) l)
    (least p.2 (necessary p.2.1 q))

theorem savings : TwoEnds.capacity 18 + 262143 = (2:ℕ)^19 := by decide

end StayOpen
