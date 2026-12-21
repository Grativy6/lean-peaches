import WindowSwap
import SplitTree

/- Balance each *recording* separately. A block records both clocks
   at k and every flag through n. It may be much smaller than the
   set on which the last display agrees. -/
noncomputable section
namespace WindowDeal
open WindowPeriod Watch GapWord WindowSwap Finset BalanceCell Masks
variable {n k : ℕ} (l : k≤n) (g : late (n+2) k) (odd : (n+2)%2=1)

include l g odd in
theorem exists_plan (d : Tag) :
    ∃ b, Good (block n k d) (red n k d false) (red n k d true) b := by
  apply deal_iff.mpr
  refine ⟨fun _ t => (marked.mp t).1,fun _ t => (marked.mp t).1,
    disjoint_left.mpr ?_,half l g odd _ _,half l g odd _ _⟩
  intro p a b
  have h := (inside.mp (marked.mp a).1).1
  have m := (member p n (last p) (changes p)).mpr ⟨h,rfl,rfl⟩
  exact disjoint_left.mp (Partners.separate odd _ _)
    (Partners.membership.mpr ⟨m,(marked.mp a).2⟩)
    (Partners.membership.mpr ⟨m,(marked.mp b).2⟩)

def policy (d : Tag) : Deal := Classical.choose (exists_plan l g odd d)

theorem ready (d : Tag) :
    Good (block n k d) (red n k d false) (red n k d true) (policy l g odd d) :=
  Classical.choose_spec (exists_plan l g odd d)

def transfer (p : Word) : ℝ :=
  if p.length=n then
    let b := policy l g odd (tag (n-k) p)
    (if p∈b.1 then 1 else 0) - (if p∈b.2 then 1 else 0)
  else 0

theorem on_block {d : Tag} {p : Word} (e : p∈block n k d) :
    transfer l g odd p=(if p∈(policy l g odd d).1 then 1 else 0) -
      (if p∈(policy l g odd d).2 then 1 else 0) := by
  obtain ⟨t,h⟩ := inside.mp e
  simp only [transfer,t,h,ite_true]

theorem even (d : Tag) : (∑ p ∈ block n k d, transfer l g odd p)=0 := by
  have h := ready l g odd d
  rw [sum_congr (s₂:=block n k d) rfl (fun _ m => on_block l g odd m),
    sum_sub_distrib,sum_boole,sum_boole,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr h.inside,inter_eq_right.mpr h.within,h.equal,sub_self]

theorem reject {p : Word} {e : Bool} (t : p.length=n) (b : Partners.repeated n e p) :
    transfer l g odd p = if e then -1 else 1 := by
  have m : p∈block n k (tag (n-k) p) := inside.mpr ⟨t,rfl⟩
  have a := ready l g odd (tag (n-k) p)
  rw [on_block l g odd m]
  cases e
  · have h := a.plus (marked.mpr ⟨m,b⟩)
    have u := disjoint_left.mp a.exclusive h
    simp [h,u]
  have h := a.minus (marked.mpr ⟨m,b⟩)
  have u := disjoint_left.mp a.exclusive.symm h
  simp [h,u]

theorem cell (r f : ℕ) :
    (∑ p ∈ fibre n r f, transfer l g odd p)=0 := by
  let S := fibre n r f
  have ok : ∀ p ∈ S, tag (n-k) p ∈ S.image (tag (n-k)) :=
    fun _ a => mem_image_of_mem _ a
  rw [← sum_fiberwise_of_maps_to ok]
  apply sum_eq_zero
  intro d m
  obtain ⟨p,u,rfl⟩ := mem_image.mp m
  obtain ⟨a,b,c⟩ := (member _ _ _ _).mp u
  have same : {q ∈ S | tag (n-k) q=tag (n-k) p}=block n k (tag (n-k) p) := by
    ext q
    rw [mem_filter,inside]
    refine ⟨fun z => ⟨((member _ _ _ _).mp z.1).1,z.2⟩,?_⟩
    rintro ⟨j,v⟩
    have e := extend_same (j.trans a.symm) v
    exact ⟨(member _ _ _ _).mpr
      ⟨j,(congrArg Prod.fst e).trans b,(congrArg Prod.snd e).trans c⟩,v⟩
  rw [same,even]

theorem sound : SplitTree.Split n (transfer l g odd) := by
  refine ⟨fun _ h => by simp [transfer,h],?_,?_⟩
  · intro p
    unfold transfer
    dsimp only
    split_ifs <;> norm_num
  intro t r f
  by_cases h : t=n
  · subst t
    exact cell l g odd r f
  exact sum_eq_zero (fun p a => by simp [transfer,((member _ _ _ _).mp a).1,h])

end WindowDeal
