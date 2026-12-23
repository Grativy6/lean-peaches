import ReadView

noncomputable section
namespace Stripes.View
open Density Frequency Stripes.Tree Window.Settling Moments

variable {k b a d e c v code : ℕ}

/-- A verified layer at a small representative determines the index
    on the entire residue class under the explicit precision test. -/
theorem from_layer {m : ℕ} (rem : k%2^e=b) (lo : a < 2^d) (le : c ≤ b)
    (base : Layer (onDisk a d (segment b c)) v m)
    (safe : preserves e a d c v) : symbol k a d+samples c a d=m+1 := by
  have dv : 2^e ∣ 2^e*(k/2^e) := dvd_mul_right _ _
  obtain ⟨ready,deg⟩ := transfer dv base safe
  rw [show 2^e*(k/2^e)+b=k by rw [←rem,Nat.div_add_mod]] at ready deg
  have flow := same_symbol lo ready (le.trans (rem ▸ Nat.mod_le _ _))
  have index := symbol_eq (k:=k) lo
  omega

theorem jet_index (rem : k%2^e=b) (lo : a < 2^d) (cut : c < a) (le : c ≤ b)
    (pos : 0 < d) (room : d ≤ v) (jet : checkJet b a d c v code)
    (safe : preserves e a d c v) :
    symbol k a d=(if code=0 then 1 else 2) := by
  have flow := from_layer rem lo le (jet_layer jet pos room) safe
  rw [show samples c a d=0 by simp [samples,cut.not_ge]] at flow
  split_ifs at * <;> omega

/-- At this fork the address is far enough that neither child can have
    index zero. A one-place loss is impossible for a binary split. -/
theorem far_fork (lo : a < 2^d) (far : tri (d+1) < a) (parent : symbol k a d=2) :
    loss (cleared k) a d=0 ∧ symbol k a (d+1)+symbol k (a+2^d) (d+1)=3 := by
  have l : symbol k a (d+1) ≠ 0 := fun z =>
    far.not_ge (weak_low (by rw [pow_succ];omega) ((symbol_zero (by rw [pow_succ];omega)).mp z))
  have r : symbol k (a+2^d) (d+1) ≠ 0 := by
    intro z
    have low : a+2^d < 2^(d+1) := by rw [pow_succ];omega
    have := weak_low low ((symbol_zero low).mp z)
    omega
  have eq := Flow.balance k lo
  have go := loss_zero_or_two_le (cleared k) a d
  unfold loss at eq ⊢
  omega

abbrev B := 26496745749838
abbrev A := 52993491499677
abbrev R := 193730979855005
abbrev U := 96865489927502

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem fork_left (rem : k%2^47=B) :
    (2*k+1)%2^48=A ∧ symbol k A 47=2 ∧ symbol k A 48=2 ∧
    symbol k R 48=1 ∧ loss (cleared k) A 47=0 := by
  have parent : symbol k A 47=2 :=
    jet_index (a:=A) (d:=47) (c:=92) (v:=134) (code:=1) rem
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  have right : symbol k R 48=1 :=
    jet_index (a:=R) (d:=48) (c:=93) (v:=140) (code:=0) rem
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  obtain ⟨z,both⟩ := far_fork (by decide) (by decide) parent
  change symbol k A 48+symbol k R 48=3 at both
  exact ⟨by unfold A B at *;omega,parent,by omega,right,z⟩

theorem fork_right (rem : k%2^47=U) :
    (2*k+1)%2^48=R ∧ symbol k A 47=2 ∧ symbol k A 48=1 ∧
    symbol k R 48=2 ∧ loss (cleared k) A 47=0 := by
  have parent : symbol k A 47=2 :=
    jet_index (a:=A) (d:=47) (c:=92) (v:=134) (code:=2) rem
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  have left : symbol k A 48=1 :=
    jet_index (a:=A) (d:=48) (c:=93) (v:=140) (code:=0) rem
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)
  obtain ⟨z,both⟩ := far_fork (by decide) (by decide) parent
  change symbol k A 48+symbol k R 48=3 at both
  exact ⟨by unfold R U at *;omega,parent,left,by omega,z⟩

theorem same_parent (rem : k%2^46=B) :
    symbol k A 47=2 ∧ loss (cleared k) A 47=0 ∧
    (symbol k A 48=2 ↔ k%2^47=B) := by
  have cases : k%2^47=B ∨ k%2^47=U := by unfold B U at *;omega
  rcases cases with h|h
  · obtain ⟨_,p,l,_,z⟩ := fork_left h
    exact ⟨p,z,iff_of_true l h⟩
  · obtain ⟨_,p,l,_,z⟩ := fork_right h
    exact ⟨p,z,by rw [l,h];decide⟩

theorem distinguish : ¬SameView 1082027908414798 B 48 := by
  intro eq
  have l := (fork_left (k:=B) (by decide)).2.2.1
  have r := (fork_right (k:=1082027908414798) (by decide)).2.2.1
  have := eq.1 48 le_rfl A (by decide)
  omega

end Stripes.View
