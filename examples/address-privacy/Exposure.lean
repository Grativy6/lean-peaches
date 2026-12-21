import Capacity

/- Two different optimizations. The strongest possible cap for
   one selected label need not be available to every label at once. -/
namespace Exposure
open Capacity Meter Counts
variable {k n : Nat}

def worst (k n : Nat) := n+1 - n/k

theorem uniform (hk : 2≤k) (n c : Nat) :
    feasible n (k:=k) (fun _ => c) ↔ worst k n ≤ c := by
  have pos : 0<k := by omega
  have price : total (k:=k) (demand n (fun _ => c)) = k*(n+1-c) :=
    constant k (n+1-c)
  have bound : k*(n+1-c) ≤ n ↔ worst k n ≤ c := by
    rw [Nat.mul_comm,← Nat.le_div_iff_mul_le pos]
    unfold worst
    rw [Nat.sub_le_iff_le_add,Nat.sub_le_iff_le_add,Nat.add_comm _ c]
  constructor
  · intro h
    exact bound.mp (price ▸ h.1)
  · intro h
    have l := bound.mpr h
    refine ⟨by rwa [price],?_⟩
    intro a
    have small := Nat.mul_le_mul_right (n+1-c) hk
    change 2*(n+1-c) ≤ n+1
    omega

theorem joint_uniform (hk : 2≤k) (n N c : Nat) :
    (∃ D : Device k n, fits D (fun _ => c) ∧ sized D N) ↔
    Compact.length k n ≤ N ∧ worst k n ≤ c := by
  rw [joint hk,uniform hk]

def limited (D : Device k n) (a : Fin k) (c : Nat) :=
  ∃ slots : List Nat, slots.length ≤ c ∧ ∀ z, final D a z → z ∈ slots

theorem unavoidable (hk : 2≤k) (D : Device k n) :
    ∃ a, ∀ xs : List Nat, (∀ z, final D a z → z ∈ xs) →
      worst k n ≤ xs.length := by
  apply Classical.byContradiction
  intro no
  have fail : fits D (fun _ => worst k n-1) := by
    intro a
    apply Classical.byContradiction
    intro none
    apply no
    refine ⟨a,?_⟩
    intro xs all
    exact Nat.le_of_not_gt (fun h => none ⟨xs,by change xs.length ≤ worst k n-1; omega,all⟩)
  have bad := (uniform hk n _).mp (necessity hk fail)
  have cap : n/k ≤ n := Nat.div_le_self _ _
  unfold worst at bad
  omega

theorem individual (hk : 2≤k) (n : Nat) (a : Fin k) (c : Nat) :
    (∃ D : Device k n, limited D a c) ↔ n+1 ≤ 2*c := by
  have pos : 0<k := by omega
  constructor
  · rintro ⟨D,xs,u,h⟩
    have sub : Blocks.places (found D pos) a n ⊆ xs := fun z p => h z (forced D pos a p)
    have l := (Blocks.no_duplicates _ _ (Nat.le_refl n)).length_le_of_subset sub
    have e := Blocks.count (found D pos) a n
    have p := Turns.spaced (Blocks.spaced (found D pos) hk) a
    omega
  · intro h
    let profile := fun b => if b=a then c else n+1
    have e : demand n profile = one a (n+1-c) := by
      funext b
      by_cases q : b=a <;> simp [demand,profile,one,q]
    have f : feasible n profile := by
      unfold feasible
      rw [e,weight]
      refine ⟨by omega,?_⟩
      intro b
      unfold one
      split <;> omega
    obtain ⟨D,v,_⟩ := sufficiency hk f
    have eq : profile a=c := by simp [profile]
    rw [← eq]
    exact ⟨D,v a⟩

/-- Give two chosen labels the same cap. On odd numbers of turns
    their individual minima are compatible. Even lengths cost one extra. -/
theorem pair (hk : 2≤k) (n : Nat) (a b : Fin k) (ne : a ≠ b) (c : Nat)
    (h : n+2 ≤ 2*c) :
    ∃ D : Device k n, limited D a c ∧ limited D b c ∧ sized D (Compact.length k n) := by
  let profile := fun x => if x=a ∨ x=b then c else n+1
  have e : demand n profile = fun x => one a (n+1-c) x + one b (n+1-c) x := by
    funext x
    by_cases q : x=a
    · subst x
      simp [profile,demand,one,ne]
    by_cases w : x=b
    · subst x
      simp [profile,demand,one,ne.symm]
    simp [profile,demand,one,q,w]
  have f : feasible n profile := by
    refine ⟨?_,?_⟩
    · rw [e,plus,weight,weight]
      omega
    intro x
    simp only [profile,demand]
    split <;> omega
  obtain ⟨D,v,w⟩ := sufficiency hk f
  have ca := v a
  have cb := v b
  simp only [profile,or_true,true_or,ite_true] at ca cb
  exact ⟨D,ca,cb,w⟩

end Exposure
