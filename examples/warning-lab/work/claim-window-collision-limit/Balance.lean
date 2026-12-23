import PlayRounds

namespace DrawBatches

def Balanced (bs : List Nat) := ∀ x∈bs, ∀ y∈bs, x≤y+1

theorem reorder {xs ys : List Nat} (p : List.Perm xs ys) :
    xs.sum=ys.sum ∧ capacity xs=capacity ys := by
  induction p with
  | nil => exact ⟨rfl,rfl⟩
  | cons x h ih => rw [List.sum_cons,List.sum_cons,capacity,capacity,ih.1,ih.2];exact ⟨rfl,rfl⟩
  | swap a b t =>
    rw [List.sum_cons,List.sum_cons,List.sum_cons,List.sum_cons,
      capacity,capacity,capacity,capacity,Nat.add_left_comm b a,Nat.mul_left_comm (b+1) (a+1)]
    exact ⟨rfl,rfl⟩
  | trans h g l r => exact ⟨l.1.trans r.1,l.2.trans r.2⟩

theorem sum_bounds (xs : List Nat) (c : Nat) :
    ((∀ x∈xs, x≤c) → xs.sum≤xs.length*c) ∧
    ((∀ x∈xs, c≤x) → xs.length*c≤xs.sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    constructor
    · intro h
      have := ih.1 (fun y m => h y (List.mem_cons_of_mem x m))
      have := h _ List.mem_cons_self
      omega
    · intro h
      have := ih.2 (fun y m => h y (List.mem_cons_of_mem x m))
      have := h _ List.mem_cons_self
      omega

theorem squeeze (u v a : Nat) (lo : u≤a) (hi : a≤v) :
    (u+1)*(v+1)≤(a+1)*(u+v-a+1) := by
  let r := a-u
  let s := v-a
  have eq : a=u+r := by unfold r;omega
  have ev : v=u+r+s := by unfold r s;omega
  have hr : u+v-a=u+s := by omega
  rw [hr,ev,eq]
  have m : (u+1)*(u+r+s+1)+r*s=(u+r+1)*(u+s+1) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    rw [Nat.mul_comm r u]
    omega
  omega

theorem best {xs ys : List Nat} (good : Balanced ys)
    (amount : xs.sum≤ys.sum) (same : xs.length=ys.length) :
    capacity xs≤capacity ys := by
  induction ys generalizing xs with
  | nil =>
    have e : xs=[] := List.length_eq_zero_iff.mp same
    subst xs;exact Nat.le_refl _
  | cons a ys ih =>
    have rest : Balanced ys := fun x m y n =>
      good x (List.mem_cons_of_mem _ m) y (List.mem_cons_of_mem _ n)
    have top := (sum_bounds ys (a+1)).1
      (fun x m => good x (List.mem_cons_of_mem _ m) a List.mem_cons_self)
    have low := (sum_bounds ys (a-1)).2 (fun x m => by
      have h := good a List.mem_cons_self x (List.mem_cons_of_mem _ m)
      omega)
    have first : ∃ u∈xs, u≤a := by
      apply Classical.byContradiction
      intro ne
      have lt := (sum_bounds xs (a+1)).2 (fun x m => by
        apply Nat.le_of_not_lt
        intro less
        exact ne ⟨x,m,by omega⟩)
      rw [same,List.length_cons,Nat.succ_mul] at lt
      rw [List.sum_cons] at amount
      omega
    obtain ⟨u,mem,le⟩ := first
    have p := List.perm_cons_erase mem
    have len := p.length_eq
    rw [List.length_cons] at len same
    obtain ⟨s,c⟩ := reorder p
    rw [s,List.sum_cons,List.sum_cons] at amount
    rw [c,capacity,capacity]
    by_cases fits : (xs.erase u).sum≤ys.sum
    · exact Nat.mul_le_mul (by omega) (ih rest fits (by omega))
    have big : ∃ v∈xs.erase u, a≤v := by
      apply Classical.byContradiction
      intro ne
      have bound := (sum_bounds (xs.erase u) (a-1)).1 (fun v m => by
        apply Nat.le_of_not_lt
        intro h
        exact ne ⟨v,m,by omega⟩)
      rw [show (xs.erase u).length=ys.length by omega] at bound
      omega
    obtain ⟨v,m,ge⟩ := big
    let zs := (xs.erase u).erase v
    have w := List.perm_cons_erase m
    have len2 : (xs.erase u).length=zs.length+1 := w.length_eq
    have mass : (xs.erase u).sum=v+zs.sum := (reorder w).1
    have minor := ih (xs:=(u+v-a)::zs) rest
      (by rw [List.sum_cons];omega) (by rw [List.length_cons];omega)
    change (u+v-a+1)*capacity zs≤_ at minor
    rw [(reorder w).2,capacity,←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (squeeze u v a le ge))
      (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ minor)

end DrawBatches
