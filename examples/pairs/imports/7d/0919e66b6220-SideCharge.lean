import PartCharges

noncomputable section
namespace Fragments
open Finset Stripes Stripes.Deep Stripes.Share Stripes.Continue
open Stripes.Reflection Stripes.Run Stripes.Seeds Stripes.Frequency Stripes.Density
open Window.Roots (places)
open scoped Classical
variable {x y a n p d e f b t r s u : ℕ}

theorem cost18 :
    Priced (fast 12 35 2036) 9 ∧ Priced (slow 12 35 2077) 188 :=
  two_charges (eighteen.mpr (by decide)) (eighteen.mpr (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i L H => at_eighteen L (by omega))

theorem cost26 :
    Priced (fast 16 33 40114) 9 ∧ Priced (slow 16 33 25447) 177 := by
  have h : Paired 26 16 40114 25447 := by unfold Paired Nat.ModEq;decide
  have tr := transfer26.move (by decide : 40114%2^16=367794%2^16)
  refine two_charges transfer26 (transfer26.reflect h) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_
  intro i L H
  exact Deep.observed tr (l:=25447) (by unfold Paired Nat.ModEq;decide) control26.1 control26.2
      (by decide) L (by unfold baseOrder;omega)

theorem cost98 :
    Priced (fast 54 14 9932909650262665) 9 ∧
    Priced (slow 54 14 8081488859219416) 76 := by
  have h : Paired 98 54 9932909650262665 8081488859219416 := by unfold Paired Nat.ModEq;decide
  have tr := transfer98.move
    (by decide : 9932909650262665%2^54=100004902197672585%2^54)
  refine two_charges transfer98 (transfer98.reflect h) (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_
  intro i L H
  exact Deep.observed tr (l:=8081488859219416) (by unfold Paired Nat.ModEq;decide) control98.1 control98.2
      (by decide) L (by unfold baseOrder;omega)

set_option maxHeartbeats 450000
set_option maxRecDepth 20000
-- Reuse the eight single-round inputs and verifications in ShareControls.
theorem priced_singles (tr : Transfer x a n p d) (pair : Paired a d x y)
    (low : x < 2^d) (hi : y < 2^d) (small : d+2 ≤ 83) :
    Priced (Share.branch x d 1 2) 5 ∧ Priced (Share.branch y d 1 2) 5 :=
  ⟨one_charge tr low small,one_charge (tr.reflect pair) hi small⟩

theorem cost50 : Priced (Share.branch 191347068 28 1 2) 5 ∧ Priced (Share.branch 77088437 28 1 2) 5 := by
  have g : Shape 50 6 4 := ⟨by decide,by decide,by decide⟩
  have t : Transfer 191347068 50 6 4 28 := continued g (by decide) (third (c:=54) (h:=103)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  exact priced_singles t (by unfold Paired Nat.ModEq;decide) (by decide) (by decide) (by decide)

theorem cost58 : Priced (Share.branch 234959514 32 1 2) 5 ∧ Priced (Share.branch 4060007839 32 1 2) 5 :=
  priced_singles (control58 (Or.inl rfl)).1 (by unfold Paired Nat.ModEq;decide)
    (by decide) (by decide) (by decide)

theorem cost66 : Priced (Share.branch 180313079568 39 1 2) 5 ∧ Priced (Share.branch 369442734385 39 1 2) 5 := by
  have g : Shape 66 7 6 := ⟨by decide,by decide,by decide⟩
  have t : Transfer 180313079568 66 7 6 39 := continued g (by decide) (third (c:=74) (h:=144)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  exact priced_singles t (by unfold Paired Nat.ModEq;decide) (by decide) (by decide) (by decide)

theorem cost114 :
    Priced (Share.branch 289996392523440908 62 1 2) 5 ∧ Priced (Share.branch 4321689625903947109 62 1 2) 5 := by
  have g : Shape 114 7 4 := ⟨by decide,by decide,by decide⟩
  have t : Transfer 289996392523440908 114 7 4 62 := continued g (by decide)
    (third (c:=122) (h:=238)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  exact priced_singles t (by unfold Paired Nat.ModEq;decide) (by decide) (by decide) (by decide)


inductive Fees : List Entry → ℕ → Prop
  | nil : Fees [] 0
  | cons {z : Entry} {xs : List Entry} {r s : ℕ} : Priced z r → Fees xs s → Fees (z::xs) (r+s)

theorem Fees.append {xs ys : List Entry} (J : Fees xs r) (K : Fees ys s) :
    Fees (xs++ys) (r+s) := by
  induction J with
  | nil => simpa
  | cons C _ ih => rw [List.cons_append,add_assoc];exact .cons C ih

theorem prices : Fees lanes 508 := by
  exact .cons cost18.1 (.cons cost18.2 (.cons cost26.1 (.cons cost26.2
    (.cons cost98.1 (.cons cost98.2 (.cons cost50.1 (.cons cost50.2
    (.cons cost58.1 (.cons cost58.2 (.cons cost66.1 (.cons cost66.2
    (.cons cost114.1 (.cons cost114.2 .nil)))))))))))))

theorem uncompressed (xs : List Stripes.Row)
    (mem : ∀ z ∈ xs, Share.tag z ∈ side) : Fees (xs.map Share.tag) xs.length := by
  induction xs with
  | nil => exact .nil
  | cons z xs ih =>
    have I := mem z (by simp)
    have C := List.all_eq_true.mp fit _ I
    rw [clean,decide_eq_true_eq] at C
    rw [List.length_cons,Nat.add_comm,List.map_cons]
    exact .cons (light _ (sound _ I) C.2.2.1 rfl) (ih (fun t T => mem t (by simp [T])))

theorem sides : Fees side 598 := by
  have H : Fees (cells.map Share.tag) 90 :=
    uncompressed cells (fun z Z => List.mem_append.mpr (.inr (List.mem_map_of_mem Z)))
  exact prices.append H

theorem assemble {xs : List Entry} (J : Fees xs r) (sep : apart xs) :
    ∃ S : Finset ℕ, S.card=amount xs ∧ Small S ∧ Price S r ∧
      ∀ k, k%P ∈ S → (places k).card+2 ≤ k ∧ ∃ z ∈ xs, k%2^z.e=z.b := by
  induction J with
  | nil => exact ⟨∅,by simp [amount],by simp [Small],by simp [Price],by simp⟩
  | @cons z zs a b pay _ ih =>
    rw [apart,Bool.and_eq_true,List.all_eq_true] at sep
    obtain ⟨T,test,value,first⟩ := pay
    obtain ⟨S,size,bound,tail,hits⟩ := ih sep.2
    have dis : Disjoint T S := by
      apply disjoint_left.mpr
      intro i l h
      have low := test.small i l
      have x0 := (test.sound i (by rwa [Nat.mod_eq_of_lt low])).1
      obtain ⟨z0,M,E⟩ := (hits i (by rwa [Nat.mod_eq_of_lt low])).2
      exact compatible (sep.1 z0 M) x0 E
    refine ⟨T ∪ S,?_,?_,first.join tail dis,?_⟩
    · rw [card_union_of_disjoint dis,value,size]
      simp [amount]
    · exact fun i mem => (mem_union.mp mem).elim (test.small i) (bound i)
    intro k h
    rcases mem_union.mp h with m|m
    · have hit := test.sound k m
      exact ⟨hit.2,z,by simp,hit.1⟩
    obtain ⟨paid,i,member,rem⟩ := hits k m
    exact ⟨paid,i,by simp [member],rem⟩

end Fragments
