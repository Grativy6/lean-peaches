import Limits
import Lean.Util.CollectAxioms

/-! An exact *path* disappears from the set of possible reports and
returns when two new observations first become feasible. For fixed
evidence, existing disagreements always persist. -/
namespace PrimeWorkshop.Change
open CleanPeaches.FirstDifferent Triangle TwoVisits

def silentGap (o : Reading) : Bool :=
  match keep change id (paths o) with
  | [] => true
  | [u,v] => decide (change u ≤ change v ∧ u ≠ v ∧ (change v ≤ 18 ∨ 21 ≤ change u))
  | _ => false

set_option maxHeartbeats 18000000 in
theorem gapCheck : readings.all silentGap := by decide +kernel

theorem between (o : Reading) (p : Path) {b : ℕ} (lo : 18 ≤ b) (hi : b < 21) :
    ¬ resolves change id (paths o) b p := by
  have k := List.all_eq_true.mp gapCheck o (complete o)
  unfold silentGap at k
  split at k
  · rename_i h
    have eq := (equivalent_iff _ _ _ _).mp (preserves change id (paths o))
    rw [←eq.2 b p,h]
    simp [resolves,has]
  · rename_i u v h
    obtain ⟨le,ne,either⟩ := of_decide_eq_true k
    rw [(window change id h le ne b).2 p]
    omega
  · contradiction

def trace (i j : ℕ) : Reading := (answer i,packet false i,packet true j)

theorem spans :
    keep change id (paths (trace 30 30)) = [(30,30),(39,30)] ∧
    keep change id (paths (trace 87 96)) = [(87,96),(87,101)] ∧
    keep change id (paths (trace 83 96)) = [(83,96),(83,101)] ∧
    keep change id (paths (trace 29 50)) = [(29,50),(29,72)] ∧
    keep change id (paths (trace 50 29)) = [(50,29),(50,8)] := by decide +kernel

theorem from_first_to_last (b : ℕ) :
    (∃ o p, resolves change id (paths o) b p) ↔ b < 18 ∨ (21 ≤ b ∧ b < 43) := by
  constructor
  · rintro ⟨o,p,h⟩
    have lastOnly : resolves change Prod.snd (paths o) b p.2 := by
      obtain ⟨fit,all⟩ := (resolves_iff ..).mp h
      exact (resolves_iff ..).mpr ⟨fit,fun x hx c => congrArg Prod.snd (all x hx c)⟩
    have hi := (finalCurrent b).mp ⟨o,p.2,lastOnly⟩
    exact or_iff_not_imp_left.mpr fun ge =>
      ⟨le_of_not_gt fun gap => between o p (le_of_not_gt ge) gap h,hi⟩
  · obtain ⟨s,t,u,v,_⟩ := spans
    rintro (low|high)
    · by_cases lo : b < 9
      · refine ⟨_,_,((window change id s (by decide) (by decide) b).2 (30,30)).mpr ?_⟩
        simpa [change] using lo
      by_cases mid : b < 14
      · refine ⟨_,_,((window change id t (by decide) (by decide) b).2 (87,96)).mpr ?_⟩
        simp [change]
        omega
      refine ⟨_,_,((window change id u (by decide) (by decide) b).2 (83,96)).mpr ?_⟩
      simp [change]
      omega
    · refine ⟨_,_,((window change id v (by decide) (by decide) b).2 (29,50)).mpr ?_⟩
      simpa [change] using high

theorem keep_disagreement {X A : Type} {cost : X → ℕ} {value : X → A}
    {xs : List X} {a : A} {i j : ℕ} (inc : i ≤ j)
    (e : has cost value xs i (some a)) : ¬ resolves cost value xs j a := by
  obtain ⟨x,hx,le,ne⟩ := e
  exact fun h => h.2 ⟨x,hx,le.trans inc,ne⟩

end PrimeWorkshop.Change
