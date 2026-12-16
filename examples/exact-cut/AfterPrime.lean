import Costs
import Rounds

/-! The prime report arrives intact. Cases with different reports
can use different follow-ups. A parameter n represents n+2 slices. -/
namespace MissingReply
open BinarySlices.Ticket CleanPeaches.CorpusReceipt
open scoped Classical

noncomputable def eligible (n f : ℕ) (seen : Set ℕ) : Stock :=
  fun j => if view n j = seen then f+1 else 0

def allViews (n r h e f : ℕ) :=
  ∀ i, plan (reply n) (r+1) h (eligible n f (view n i)) e

theorem remaining {Q : Type} (ask : Test Q) {key : MissingReply.Model → Q}
    (ok : targets ask key) (s : Stock) (r h e : ℕ) :
    plan ask (r+1) h s e ↔
    resolved s ∨ total s + e + (if live s then e / (3*r+2) else 0) ≤ h+1 := by
  by_cases all : live s
  · have many : ¬resolved s := fun z => (by decide : (0:MissingReply.Model) ≠ 1) (z 0 1 all.1 all.2.1)
    rw [ite_eq_left all,or_iff_right many]
    have convert (t : ℕ) : e < threshold r t ↔ e/(3*r+2) ≤ t := by
      unfold threshold
      rw [Nat.mul_comm,←Nat.div_lt_iff_lt_mul (by omega)]
      omega
    constructor
    · intro yes
      obtain ⟨t,len,b⟩ := necessary ask yes all
      rw [convert] at b
      omega
    intro le
    exact enough ask ok all ⟨_,le,(convert _).mpr (le_refl _)⟩
  rw [ite_eq_right all,Nat.add_zero]
  constructor
  · intro yes
    exact or_iff_not_imp_left.mpr (plan_lower ask yes)
  intro either
  apply any_rounds ask _ r
  apply last_pair ask ok all
  intro i j ne a b
  have t := either.resolve_left (fun done => ne (done i j a b))
  have sub : s i + s j ≤ total s := by
    unfold total
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | simp
    all_goals omega
  omega

theorem tied {n : ℕ} (pos : 1 ≤ n) (same : ∀ i, view n i = view n 0)
    (r h e f : ℕ) : allViews n r h e f ↔ roundCost r e f ≤ h := by
  have all (i : MissingReply.Model) : eligible n f (view n i) = start f := by
    funext j
    exact ite_eq_left ((same j).trans (same i).symm)
  simp only [allViews,all,rounds_iff _ (low_targets pos)]
  simp

theorem full_six (k r h e f : ℕ) :
    allViews (6*k+4) r h e f ↔ roundCost r e f ≤ h :=
  tied (by omega) (every_six_tie k) r h e f

theorem clear_three (r h e f : ℕ) : allViews 1 r h e f := by
  obtain ⟨a,read⟩ := zero_bit
  have recover (i j : MissingReply.Model) (x : view 1 i = view 1 j) : i = j :=
    (decodes_iff ..).mp read i j x (by
      apply Fin.ext
      have ai := (a i).isLt
      have aj := (a j).isLt
      norm_num at ai aj
      omega)
  intro i
  apply (remaining _ (low_targets (by decide : 1 ≤ 1)) ..).mpr
  left
  intro u v hu hv
  have agrees (z) (pos : 0 < eligible 1 f (view 1 i) z) : view 1 z = view 1 i := by
    by_contra bad
    simp [eligible,bad] at pos
  exact recover u v ((agrees u hu).trans (agrees v hv).symm)

theorem pair_only {n : ℕ} (lo : 2 ≤ n) (seen : ¬closed n) (r h e f : ℕ) :
    allViews n r h e f ↔ gap e f ≤ h := by
  have diff : view n 1 ≠ view n 2 := by
    intro eq
    rcases ambiguous lo with a|b
    · exact seen ⟨(zero_one lo).mp a,(zero_two lo).mp (a.trans eq)⟩
    exact seen ⟨(zero_one lo).mp (b.trans eq.symm),(zero_two lo).mp b⟩
  have price := remaining (reply n) (low_targets (by omega : 1 ≤ n))
  have cases3 (P : MissingReply.Model → Prop) :
      (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
    constructor
    · exact fun yes => ⟨yes 0,yes 1,yes 2⟩
    rintro ⟨a,b,c⟩ i
    fin_cases i <;> first | exact a | exact b | exact c
  unfold allViews
  rw [cases3]
  rcases ambiguous lo with ab|ac
  · simp only [price,resolved_iff,live,total,eligible,ab]
    simp [diff,Ne.symm diff,gap]
    omega
  simp only [price,resolved_iff,live,total,eligible,ac]
  simp [diff,Ne.symm diff,gap]
  omega

theorem after_prime {n : ℕ} (lo : 2 ≤ n) (r h e f : ℕ) :
    allViews n r h e f ↔ (if closed n then roundCost r e f else gap e f) ≤ h := by
  by_cases hide : closed n
  · rw [ite_eq_left hide]
    exact tied (by omega) (collapsed lo hide) r h e f
  rw [ite_eq_right hide]
  exact pair_only lo hide r h e f

#print axioms full_six
#print axioms after_prime
end MissingReply
