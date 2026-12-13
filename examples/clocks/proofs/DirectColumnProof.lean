import DirectColumn
import CollatzMarks.Across.Three
import CleanPeaches.Translation.Permits

/-! Connect the standalone program to the exact search. A binary
prefix and the seven-trit column leave precisely the same range
of answers as the column alone. -/
namespace DirectColumnProof
open DirectColumn CollatzMarks Across Finset CleanPeaches.Layer
variable {n m d : ℕ}

theorem probe_tree (f s h y : ℕ) :
    probe f s h y = (search f s h y).read 0 := by
  induction f generalizing s h y with
  | zero => rfl
  | succ f ih =>
    rw [probe,search]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    by_cases tag : y%3=2
    · rw [if_pos tag,Tree.both,Tree.read,if_pos (by decide : 0%3=0),ih,ih]
      simp [tag,Across.branch]
    simp [tag,ih]

theorem exact (mark : n%12=5) : hit n=true ↔ Direct n 12 := by
  rw [hit,probe_tree,sound (by decide : 0+20=20) (by decide : 0≤12),value]
  simpa only [Nat.mul_zero,Nat.add_zero] using reach_root mark

theorem count (r : ℕ) : population r = height r := by
  rw [population,←List.sum_toFinset _ List.nodup_range,List.toFinset_range,total]
  apply sum_congr rfl
  intro u _
  have eq := (exact (by omega : (5+12*(DirectColumn.column r+729*u))%12=5)).trans
    (answer (DirectColumn.column r+729*u)).symm
  exact congrArg Bool.toNat (Bool.eq_iff_iff.mpr eq)

abbrev Mark := {x : ℕ // x%12=5}
def record (x : Mark) := x.val%2187
def parity (L : ℕ) (x : Mark) := x.val%2^L
def ask (b : Bool) (x : Mark) := hit x.val=b

theorem all_digits (L : ℕ) (x : Mark) (b : Bool) :
    Permits record (parity L) (ask b) x ↔
      ∀ u < 729, wins (record x) u=b := by
  have read (y : Mark) : hit y.val = wins (record y) (suffix y.val) :=
    Bool.eq_iff_iff.mpr ((exact y.property).trans (represents y.property).symm)
  constructor
  · intro permit u small
    obtain ⟨j,⟨_,tag⟩,_⟩ := permute x.val 0 L u small
    let y : Mark := ⟨Thin.start x.val (0+2^L*j),by have := x.property; unfold Thin.start; omega⟩
    have col : record y=record x := congrArg Prod.snd (LocalFloor.fixed x.val (0+2^L*j))
    have eq : parity L y=parity L x := by
      change Thin.start x.val (0+2^L*j) ≡ x.val [MOD 2^L]
      rw [Thin.start,Nat.zero_add]
      exact Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    have value : hit y.val=b := permit y col eq
    rw [read y,col,show suffix y.val=u from tag] at value
    exact value
  intro all y a _
  unfold ask
  rw [read y,a]
  exact all _ (Nat.mod_lt _ (by decide : 0 < 729))

theorem yes (L : ℕ) (x : Mark) :
    Permits record (parity L) (ask true) x ↔ population (record x)=729 := by
  rw [all_digits,count,total]
  let s := (range 729).filter fun i => wins (record x) i=true
  have size : s.card = ∑ i ∈ range 729, (wins (record x) i).toNat := by
    unfold s; rw [card_filter]
    exact sum_congr rfl (fun i _ => by cases wins (record x) i <;> rfl)
  rw [←size]
  constructor
  · intro all
    have eq : s=range 729 := filter_true_of_mem fun i m => all i (mem_range.mp m)
    rw [eq,card_range]
  intro high u small
  have eq : s=range 729 :=
    eq_of_subset_of_card_le (filter_subset ..) (by rw [high,card_range])
  have mem : u∈s := eq.symm ▸ mem_range.mpr small
  exact (mem_filter.mp mem).2

theorem no (L : ℕ) (x : Mark) :
    Permits record (parity L) (fun y => ¬ask true y) x ↔ population (record x)=0 := by
  have neg : (fun y => ¬ask true y) = ask false := by funext y; simp [ask]
  rw [neg,all_digits,count,total,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [mem_range]

theorem open_at (L : ℕ) (x : Mark) :
    OpenAt record (parity L) (ask true) x ↔
      population (record x) ≠ 729 ∧ population (record x) ≠ 0 := by
  rw [OpenAt,yes,no]

theorem triple (L floor : ℕ) :
    (∃ x > floor, Asks 137 L x 12 31) ∧
    (∃ y > floor, Asks 137 L y 13 33) ∧
    (∃ z > floor, Asks 137 L z 14 35) := Across.triple (by decide) (by decide) L floor

#print axioms DirectColumnProof.exact
#print axioms DirectColumnProof.open_at
#print axioms DirectColumnProof.triple
end DirectColumnProof
