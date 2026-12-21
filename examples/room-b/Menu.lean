import Survivors

/- Choose as many zero arms as the quota permits, all inside a
   prescribed eligible set. Every zero is paid for by one double. -/
noncomputable section
namespace Menu
open GapWord Finset Pairing Quota

structure Fits (b : Bool) (S : Finset Word) (x : Word → ℝ) : Prop where
  legal : valid S x
  tag : b=true → bit S x
  missing : (∑ p∈S, gone (x p)) = limit b S.card

variable {S T : Finset Word} {x y : Word → ℝ} {b : Bool}

theorem copy (g : Fits b S x) (e : ∀ p∈S, y p=x p) : Fits b S y := by
  refine ⟨⟨fun p h => by rw [e p h];exact g.legal.1 _ h,
    (sum_congr rfl e).trans g.legal.2⟩,?_,?_⟩
  · intro yes
    obtain ⟨u,v,h⟩ := g.tag yes
    exact ⟨u,v,fun p l => by rw [e p l];exact h p l⟩
  exact (sum_congr rfl fun p h => congrArg gone (e p h)).trans g.missing

theorem small (b : Bool) (n : ℕ) : 2*limit b n ≤ n := by unfold limit;split <;> omega

theorem pick (sub : T ⊆ S) (room : limit b S.card ≤ T.card) :
    ∃ x, Fits b S x ∧ ∀ p∈S, x p=0 → p∈T := by
  let m := limit b S.card
  have le : 2*m ≤ S.card := small b _
  obtain ⟨A,atT,a⟩ := exists_subset_card_eq room
  have asub := atT.trans sub
  change A.card=m at a
  have enough : m≤(S\A).card := by rw [card_sdiff_of_subset asub];omega
  obtain ⟨B,part,d⟩ := exists_subset_card_eq enough
  have bsub : B ⊆ S := fun _ h => (mem_sdiff.mp (part h)).1
  have sep (p) (h : p∈B) : p∉A := (mem_sdiff.mp (part h)).2
  let x := fun p => (1:ℝ) - (if p∈A then 1 else 0) + (if p∈B then 1 else 0)
  have zero (p) : x p=0 ↔ p∈A := by
    by_cases h : p∈B
    · norm_num [x,h,sep _ h]
    by_cases g : p∈A <;> simp [x,h,g]
  have values (p) : x p=0 ∨ x p=1 ∨ x p=2 := by
    by_cases h : p∈B
    · norm_num [x,h,sep _ h]
    by_cases g : p∈A <;> simp [x,h,g]
  refine ⟨x,⟨⟨fun p _ => values p,?_⟩,?_,?_⟩,fun p _ g => atT ((zero p).mp g)⟩
  · unfold x
    rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      sum_ite_mem S A (fun _ => (1:ℝ)),sum_ite_mem S B (fun _ => (1:ℝ)),
      inter_eq_right.mpr asub,inter_eq_right.mpr bsub,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,a,d]
    ring
  · intro yes
    by_cases e : m=0
    · have az := card_eq_zero.mp (a.trans e)
      have bz := card_eq_zero.mp (d.trans e)
      exact ⟨1,1,fun p _ => .inl (by simp [x,az,bz])⟩
    have eq : 2*m=S.card := by
      unfold m limit at e ⊢
      rw [yes] at e ⊢
      simp only [Bool.true_and,beq_iff_eq] at e ⊢
      split_ifs at e ⊢ <;> omega
    have all : B=S\A := eq_of_subset_of_card_le part (by rw [card_sdiff_of_subset asub];omega)
    refine ⟨0,2,fun p h => ?_⟩
    by_cases g : p∈A
    · exact .inl ((zero p).mpr g)
    have t : p∈B := by rw [all];exact mem_sdiff.mpr ⟨h,g⟩
    right;norm_num [x,t,g]
  · simp only [gone,zero]
    rw [sum_ite_mem S A (fun _ => (1:ℕ)),inter_eq_right.mpr asub,sum_const,smul_eq_mul,
      mul_one,a]

end Menu
