import Actuate

/- Pay half the weakest pattern off the trigger. This is exactly the
   split that maximizes the smallest next pattern. On the trigger the
   objective changes to maximal immediate common release. -/
noncomputable section
namespace Maximin
open Pattern Flow Moving Reserve TwoEnds Endpoints Report Earned Erasure
variable {w v : Rates} {b N j n D : ℕ}

theorem half_best (h : Law w) (m : light w n j) :
    (∀ r, r≤n+1 → w n j/2 ≤ w (n+1) r) ↔ w (n+1) (n+1) = w n j/2 := by
  constructor
  · intro best
    linarith only [best _ le_rfl,best j (by have := m.1;omega),Flow.split h n j m.1]
  intro pay r l
  rcases eq_or_lt_of_le l with e|e
  · exact e.symm ▸ pay.ge
  have q : r≤n := by omega
  linarith only [Flow.split h n r q,m.2 r q,pay]

theorem can_pay_half (h : Law w) (m : light w n j) :
    ∃ v, same w v n ∧ (∀ r, r≤n+1 → w n j/2 ≤ v (n+1) r) := by
  have avail := can_release h m
  have less : w n j/2 ≤ w n j := by linarith only [avail.1]
  have ok : available w n (w n j/2) :=
    ⟨by linarith only [avail.1],fun i q => less.trans (avail.2 i q)⟩
  have base := once_law h ok
  refine ⟨_,base,?_⟩
  intro r q
  rw [once,ite_eq_right (by omega : ¬n+1≤n)]
  by_cases le : r≤n
  · rw [ite_eq_left le]
    linarith only [m.2 r le]
  simp [show r=n+1 by omega]

theorem largest (h : Law w) (m : light w n j) :
    (∀ v, same w v n → v (n+1) (n+1) ≤ w (n+1) (n+1)) ↔ w (n+1) (n+1) = w n j := by
  have cap (v) (p : same w v n) : v (n+1) (n+1) ≤ w n j := by
    have q := Flow.split p.1 n j m.1
    linarith only [q,p.2 n le_rfl j m.1,p.1.nonneg (n+1) j (by have := m.1;omega)]
  constructor
  · intro best
    have use := best _ (once_law h (can_release h m))
    simp [once] at use
    exact le_antisymm (cap w ⟨h,fun _ _ _ _ => rfl⟩) use
  exact fun full v p => (cap v p).trans_eq full.symm

theorem open_before (a : Law w) {t : ℕ} (hit : 0<w t t) (lt : n<t) :
    full w n := by
  intro i l
  have alive := hit.trans_le (move_before a (show n+1≤t by omega))
  exact alive.trans_le (by linarith only [Flow.split a n i l,a.nonneg (n+1) i (by omega)])

theorem minimum_online (p : optimal w b N D) (start : 0 < N) :
    balanced w b N := by
  let t := N+b+2
  have e : present w t (capacity t) := ends p
  refine ⟨e.1,open_before e.1 e.2.2.2 (by unfold t;omega),?_⟩
  intro n l i mi
  rcases lt_trichotomy n t with lt|eq|gt
  · let ordinary := (1-amount t)*fair n
    have one : w n 1=ordinary := by
      rw [snapshot e lt.le (show 1≤n by omega)]
      simp [ordinary,Parking.blend,Settlement.stop]
    have bottom : ordinary ≤ w n i := by
      rw [snapshot e lt.le mi.1]
      exact le_add_of_nonneg_right (mul_nonneg (by unfold amount;positivity)
        ((Settlement.legal 0).nonneg _ _ mi.1))
    have wi : w n i = ordinary := le_antisymm ((mi.2 1 (by omega)).trans_eq one) bottom
    have move : w (n+1) (n+1) = (1-amount t)*fair (n+1) := by
      rw [snapshot e lt le_rfl]
      simp [Parking.blend,Settlement.stop]
    have halfEq := congrArg ((1-amount t)*·) (half n)
    unfold ordinary at wi
    rw [mul_add,← move,← wi] at halfEq
    exact ⟨fun _ => by linarith only [halfEq],fun risk => (lt.not_ge (earliest risk)).elim⟩
  · subst n
    have old : w (t+1) 1 = 0 := by
      rw [at_first e (show 1≤t by unfold t;omega),ite_eq_right (by decide : (1:ℕ)≠0)]
    have one : 1≤t := by unfold t;omega
    refine ⟨fun no => (no (now b N)).elim,fun _ => ?_⟩
    linarith only [mi.2 1 one,old,Flow.split e.1 t 1 one,Flow.split e.1 t i mi.1,
      e.1.nonneg (t+1) i (by have := mi.1;omega)]
  have t1 : 1≤t := by unfold t;omega
  have er : w n 1 = 0 := by
    rw [forever e (by omega) gt 1 (by omega),at_first e t1,ite_eq_right (by decide : (1:ℕ)≠0)]
  have z := le_antisymm ((mi.2 1 (by omega)).trans_eq er) (e.1.nonneg n i mi.1)
  simp [no_new e (by omega) gt,z]

end Maximin
