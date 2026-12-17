module
public import New.Reduction.PrimeSums
public import New.Reduction.Data.LevelAndTwists
import Mathlib.Tactic

/-! One less b-place. The numerical fields, principal primes,
auxiliary level and algebraic witnesses are unchanged. -/
@[expose] public section
namespace TwoTotals
open New Data Finset Real
noncomputable section
open scoped Classical
variable {P : Parameters} (D : Data P)

def floorAt (S : Finset D.Φ) : ℝ :=
  P.logLevelMin D.towerExp D.m (P.placeWeight S D.natX D.natX₁ D.natB) D.M D.logB

theorem shift (i : D.Φ) (mem : i ∈ D.bPlaces) :
    D.logLevelTarget - floorAt D (D.bPlaces.erase i) =
      (D.m:ℝ) * (D.logB - log D.offWeight) / D.f := by
  let u := fun j ↦ log (D.weight j)
  let v := fun j ↦ log (P.placeWeight (D.bPlaces.erase i) D.natX D.natX₁ D.natB j)
  have away : (∑ j ∈ univ.erase i, u j) = ∑ j ∈ univ.erase i, v j := by
    refine sum_congr rfl (fun j h ↦ ?_)
    have ne := (mem_erase.mp h).1
    simp only [u,v,D.weight_eq,Parameters.placeWeight,mem_erase,and_iff_right ne]
  have ue : u i = D.logB := by
    rw [show u i = log D.natB by simp [u,D.weight_eq,mem],D.cast_natB]
    exact log_exp _
  have ve : v i = log D.offWeight := by
    simp [v,Parameters.placeWeight,offWeight,a]
  have diff : (∑ j, u j) - ∑ j, v j = D.logB - log D.offWeight := by
    rw [← sum_erase_add univ u (mem_univ i),← sum_erase_add univ v (mem_univ i),away,ue,ve]
    ring
  rw [←diff]
  unfold u v logLevelTarget floorAt Parameters.logLevelMin
  ring

theorem room (i : D.Φ) (mem : i ∈ D.bPlaces) :
    0 ≤ D.logLevelTarget - floorAt D (D.bPlaces.erase i) ∧
    D.logLevelTarget - floorAt D (D.bPlaces.erase i) ≤ 1 := by
  rw [shift D i mem]
  have f : (0:ℝ) < D.f := HasLogBound.pos D
  have low := log_nonneg (show (1:ℝ) ≤ D.offWeight from D.le_of_hasLogBound)
  have high : log D.offWeight ≤ D.logB :=
    (log_le_log (HasLogBound.pos D) (show (D.offWeight:ℝ) ≤ D.b from D.le_of_hasLogBound)).trans_eq
      (log_exp D.logB)
  constructor
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr high)) f.le
  · apply (div_le_one f).mpr
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ low) (Nat.cast_nonneg _)).trans D.le_of_hasLogBound

structure Neighbor (E : Data P) : Prop where
  x : E.natX = D.natX
  y : E.natX₁ = D.natX₁
  b : E.natB = D.natB
  lifts : E.m = D.m
  rank : E.r = D.r
  tower : E.towerExp = D.towerExp
  level : E.N = D.N
  pair : E.levelPrime = D.levelPrime
  first : E.piMBar = D.piMBar
  second : HEq E.piN D.piN
  places : ∃ i ∈ D.bPlaces, HEq E.bPlaces (D.bPlaces.erase i)
  count : #E.bPlaces + 1 = #D.bPlaces

structure Ready : Prop where
  count : 2 * (#D.aPlaces:ℝ) ≤ #D.bPlaces * D.logB
  level : log D.N + 1 ≤ D.logLevelTarget + √D.logB

theorem erase_one (ready : Ready D) (i : D.Φ) (mem : i ∈ D.bPlaces) :
    ∃ E : Data P, Neighbor D E ∧ HEq E.bPlaces (D.bPlaces.erase i) := by
  have one : D.logB ≤ (#D.aPlaces:ℝ) := by rw [D.card_aPlaces]; exact D.le_of_hasLogBound
  have count := card_erase_add_one mem
  have count' : (#(D.bPlaces.erase i):ℝ) + 1 = #D.bPlaces := by exact_mod_cast count
  have enough : (TauCeti.OneSidedBound.towerDeg D.towerExp:ℝ) ≤ #(D.bPlaces.erase i)*D.logB := by
    rw [←D.card_aPlaces]
    linarith only [one,ready.count,congrArg (· * D.logB) count']
  have sparse : P.IsSparse D.towerExp ((D.r+1-D.m)*(5*D.r)) (D.bPlaces.erase i) := by
    intro l p bound a b apos ab small φ
    rintro ⟨s,hs,t,ht,r,hr,tail⟩
    exact D.sparse l p bound a b apos ab small
      ⟨s,(mem_erase.mp hs).2,t,(mem_erase.mp ht).2,r,(mem_erase.mp hr).2,tail⟩
  have high := room D i mem
  have ok : log D.N ∈ Set.Icc (floorAt D (D.bPlaces.erase i))
      (floorAt D (D.bPlaces.erase i) + √D.logB) := by
    constructor <;> linarith only [high.1,high.2,D.log_N_mem_Icc_logLevelTarget.1,ready.level]
  let E : Data P := { D with
    bPlaces := D.bPlaces.erase i
    placeClass_of_mem_bPlaces := fun s h ↦ D.placeClass_of_mem_bPlaces s (mem_erase.mp h).2
    towerDeg_le_card_bPlaces_mul := enough
    sparse := sparse
    log_N_mem := ok }
  exact ⟨E,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,HEq.rfl,⟨i,mem,HEq.rfl⟩,count⟩,HEq.rfl⟩

theorem neighbor (ready : Ready D) : ∃ E : Data P, Neighbor D E := by
  have a : (0:ℝ) < #D.aPlaces := by rw [D.card_aPlaces];exact HasLogBound.pos D
  have l : 0 < D.logB := HasLogBound.pos D
  have pos := (mul_pos_iff_of_pos_right l).mp ((mul_pos two_pos a).trans_le ready.count)
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp pos)
  obtain ⟨E,n,_⟩ := erase_one D ready i hi
  exact ⟨E,n⟩

end
end TwoTotals
end
