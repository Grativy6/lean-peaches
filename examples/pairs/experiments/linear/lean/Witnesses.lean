import Diamond
namespace Roster
open ClosingTime CherryPicker

-- The report includes the surviving sales in order and trial blanks by position.
def allowed (d n : Nat) (x : Book) (z : Batch) (y : Book) (r : Report) :=
  Possible d x y ∧ Valid n d z r ∧ x.length-y.length+gaps r≤d
def tells {m : Nat} (d n : Nat) (tag : Book → Batch → Fin m) :=
  ∀ x z a b y r, allowed d n x z y r → allowed d n a b y r → tag x z=tag a b →
    ((x=y ↔ a=y) ∧ (Hidden z r ↔ Hidden b r))
def basic (d n m : Nat) := ∃ tag : Book → Batch → Fin m, tells d n tag
def works (d n m : Nat) :=
  ∃ tag : Book → Batch → Fin m, ∀ x z a b y r,
    allowed d n x z y r → allowed d n a b y r → tag x z=tag a b →
    ((x=y ↔ a=y) ∧ (Hidden z r ↔ Hidden b r) ∧ (Inflated z r ↔ Inflated b r))
theorem original (n m : Nat) : works 4 n m ↔ LastCrate.SharedFour n m := Iff.rfl

variable {n d m i j k x a : Nat}
theorem forgetRate (h : works d n m) : basic d n m := by
  obtain ⟨tag,ok⟩ := h
  exact ⟨tag,fun _ _ _ _ _ _ one two same =>
    let r := ok _ _ _ _ _ _ one two same
    ⟨r.1,r.2.1⟩⟩

-- Reports for two nested batches. Their number of blanks matters here.
theorem common (le : i≤j) (cap : j<height d n) :
    ∃ r, Valid n d (stair n i) r ∧ Valid n d (stair n j) r ∧
      gaps r=j-i ∧ ((Hidden (stair n i) r ↔ Hidden (stair n j) r) → i=j) := by
  unfold height at cap
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · subst j
    let z := stair n i
    have sz : z.length=n := by simp [z,stair];omega
    have all (b : Batch) : Truth b (b.map some) := by
      induction b with
      | nil => exact .nil
      | cons u t ih => exact .keep u ih
    have g : gaps (z.map some)=0 := by apply List.count_eq_zero_of_not_mem;simp
    have alive := (totals (all z)).1
    rw [sz,g] at alive
    have h : Valid n d z (z.map some) := ⟨sz,all z,by omega,by omega⟩
    exact ⟨_,h,h,by omega,fun _ => rfl⟩
  · obtain ⟨p,q,a,b,_⟩ := opposite (N:=n) (k:=d) lt (by omega) (by omega) (by omega)
    exact ⟨_,p,q,by simp [gaps,shared,List.count_replicate],fun e => (a (e.mpr b)).elim⟩

def key {m : Nat} (tag : Book → Batch → Fin m) (n : Nat) (p : Nat × Nat) :=
  tag (List.range p.1) (stair n p.2)
theorem conflict {tag : Book → Batch → Fin m} (ok : tells d n tag)
    (u v : Nat × Nat) (le : u.2≤v.2) (cap : v.2<height d n)
    (dist : gap u.1 v.1+gap u.2 v.2<d+1) (same : key tag n u=key tag n v) : u=v := by
  rcases u with ⟨x,i⟩;rcases v with ⟨a,j⟩
  dsimp only [key] at le cap dist same
  unfold gap at dist
  obtain ⟨r,t,u,g,diff⟩ := common le cap
  let y := List.range (min x a)
  have left : allowed d n (List.range x) (stair n i) y r :=
    ⟨⟨List.nodup_range,List.range_sublist.mpr (Nat.min_le_left _ _),
      by simp only [y,List.length_range];omega⟩,t,by simp only [y,List.length_range,g];omega⟩
  have right : allowed d n (List.range a) (stair n j) y r :=
    ⟨⟨List.nodup_range,List.range_sublist.mpr (Nat.min_le_right _ _),
      by simp only [y,List.length_range];omega⟩,u,by simp only [y,List.length_range,g];omega⟩
  obtain ⟨books,trial⟩ := ok _ _ _ _ _ _ left right same
  apply Prod.ext _ (diff trial)
  rcases Nat.le_total x a with l|l
  · have e := books.mp (congrArg List.range (Nat.min_eq_left l).symm)
    simpa [y,Nat.min_eq_left l] using (congrArg List.length e).symm
  · have e := books.mpr (congrArg List.range (Nat.min_eq_right l).symm)
    simpa [y,Nat.min_eq_right l] using congrArg List.length e

theorem lower (h : basic d n m) : price d n≤m := by
  obtain ⟨tag,ok⟩ := h
  have cap : height d n≤d+1 := Nat.min_le_right _ _
  let cell := point (d+1) (height d n)
  let label (k : Fin (price d n)) := key tag n (cell k.val)
  have inj : Function.Injective label := by
    intro i j same
    have u := counted cap i.isLt
    have v := counted cap j.isLt
    apply Fin.ext;apply distinct cap i.isLt j.isLt
    rcases Nat.le_total (cell i.val).2 (cell j.val).2 with l|l
    · exact conflict ok _ _ l v.1 (near u.2.1 v.2.1) same
    · exact (conflict ok _ _ l u.1 (near v.2.1 u.2.1) same.symm).symm
  have uniq : ((List.finRange _).map label).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange _).imp inj.ne)
  have sub : (List.finRange _).map label ⊆ List.finRange m := fun i _ => List.mem_finRange i
  simpa using uniq.length_le_of_subset sub

end Roster
