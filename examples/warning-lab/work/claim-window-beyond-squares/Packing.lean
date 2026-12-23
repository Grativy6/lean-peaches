import DivisorMotion
noncomputable section
namespace Window.Beyond
open Window.FactorGap Finset Window.K Window.Warning Window.Center

open scoped Classical
variable {k A H M J x y u v : ℕ} {s : Finset ℕ}

def nextTo (s : Finset ℕ) (A x : ℕ) := ∃ y∈s, x<y ∧ y-x≤move A

theorem small_steps (scale : M≤(A*k)*(A*k)) (good : ∀ x∈s,k/128<x ∧ Near M J x) :
    (s.filter (nextTo s A)).card ≤ move A*(fall A*(2*J)) := by
  let r := s.filter (nextTo s A)
  have pairs (x : ℕ) : ∃ y, x∈r → y∈s ∧ x<y ∧ y-x≤move A := by
    by_cases inR : x∈r
    · obtain ⟨y,spec⟩ := (mem_filter.mp inR).2
      exact ⟨y,fun _ => spec⟩
    exact ⟨0,fun h => (inR h).elim⟩
  choose partner P using pairs
  let label := fun x =>
    (partner x-x,depthAt M x-depthAt M (partner x),displacement M J x (partner x))
  have small : r.card ≤ ((Icc 1 (move A)) ×ˢ
      (Icc 1 (fall A)) ×ˢ range (2*J)).card := by
    apply card_le_card_of_injOn label
    · intro x hx
      obtain ⟨inside,lt,close⟩ := P x hx
      obtain ⟨l,p⟩ := good x (mem_filter.mp hx).1
      have q := (good _ inside).2
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp [label];omega,close⟩,
        mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp [label];have := down p q lt;omega,
          small_fall scale l p q lt close⟩,mem_range.mpr (move_cost p q)⟩⟩
    intro x hx y hy eq
    simp only [label,Prod.mk.injEq] at eq
    exact unique_motion (good x (mem_filter.mp hx).1).2 (good _ (P x hx).1).2
      (good y (mem_filter.mp hy).1).2 (good _ (P y hy).1).2 (P x hx).2.1 (P y hy).2.1
      eq.1 eq.2.1 eq.2.2
  simpa only [card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range] using small

theorem spaced (hi : ∀ x∈s,x≤H) (pos : 0<A) :
    (s.filter fun x => ¬nextTo s A x).card ≤ H/move A+1 := by
  have width : 0<move A := by unfold move;omega
  have close {x y : ℕ} (same : x/move A=y/move A) : y-x≤move A := by
    have eq := Nat.div_add_mod y (move A)
    rw [←same] at eq
    have := Nat.mul_div_le x (move A)
    have := Nat.mod_lt y width
    omega
  apply decode_bound (f:=fun x => x/move A)
  · exact fun x hx => Nat.div_le_div_right (hi _ (mem_filter.mp hx).1)
  intro x hx y hy eq
  obtain ⟨px,no⟩ := mem_filter.mp hx
  obtain ⟨py,other⟩ := mem_filter.mp hy
  rcases lt_trichotomy x y with l|r|u
  · exact (no ⟨y,py,l,close eq⟩).elim
  · exact r
  exact (other ⟨x,px,u,close eq.symm⟩).elim

theorem packing (scale : M≤(A*k)*(A*k)) (good : ∀ x∈s,k/128<x ∧ Near M J x)
    (hi : ∀ x∈s,x≤H) (pos : 0<A) :
    s.card ≤ H/move A + 1 + move A*(fall A*(2*J)) := by
  have a := small_steps scale good
  have b := spaced hi pos
  rw [←card_filter_add_card_filter_not (s:=s) (nextTo s A),add_comm]
  exact Nat.add_le_add b a

end Window.Beyond
