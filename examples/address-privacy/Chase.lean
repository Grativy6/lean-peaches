import Gap

/- Against a fixed reader we can force a late shared address.
   Track two prefixes with different last labels. One is forced
   to the target, the other is at most one unit behind in the bound. -/
namespace Chase
open Blocks Shared Gap
variable {k n t : Nat}

def force (tag : Nat → Fin k) (n t : Nat) (a : Fin k) (P : Nat → Prop) :=
  ∃ s : Nat → Fin k, Turns.legal s (t+1) ∧ s t=a ∧
    ∀ B : Layout k n, reads tag B → (∀ i, i ≤ t → B.edge i=s i) →
      P (B.site t (B.edge t))

def hard (tag : Nat → Fin k) (n t : Nat) (a : Fin k) (b : Nat) :=
  force tag n t a (fun j => b≤j)

def pair (tag : Nat → Fin k) (n t b : Nat) :=
  ∃ x y, x ≠ y ∧ hard tag n t x b ∧ hard tag n t y (b-1)

theorem roll {tag : Nat → Fin k} {a b} (h : hard tag n t a b) (y : Fin k) (e : a≠y)
    {P : Nat → Prop}
    (step : ∀ B : Layout k n, reads tag B → B.edge t=a → B.edge (t+1)=y →
      b ≤ B.site t (B.edge t) → P (B.site (t+1) (B.edge (t+1)))) :
    force tag n (t+1) y P := by
  obtain ⟨s,p,x,w⟩ := h
  let next := fun i => if i=t+1 then y else s i
  have prior : ∀ i, i≤t → next i=s i := fun i l => ite_eq_right (by omega)
  have eq : next (t+1)=y := by simp [next]
  refine ⟨next,?_,eq,?_⟩
  · intro i lt
    by_cases u : i=t
    · subst i
      rwa [prior _ (by omega),x,eq]
    rw [prior i (by omega),prior (i+1) (by omega)]
    exact p i (by omega)
  · intro B r v
    have back : ∀ i, i≤t → B.edge i=s i :=
      fun i l => (v i (by omega)).trans (prior i l)
    exact step B r ((back t (Nat.le_refl t)).trans x) ((v _ (by omega)).trans eq)
      (w B r back)

theorem collect (hk : 3≤k) {tag : Nat → Fin k} (reader : Nat → Fin k) (lo : Nat)
    (h : ∀ a, force tag n t a (fun z => reader (max lo z)=a)) :
    pair tag n t (lo+k-1) := by
  obtain ⟨x,f⟩ := empty (by omega) reader lo
  obtain ⟨y,ne,g⟩ := second (by omega) reader lo x
  obtain ⟨s,p,q,u⟩ := h x
  obtain ⟨r,v,b,w⟩ := h y
  refine ⟨x,y,ne.symm,⟨s,p,q,?_⟩,r,v,b,?_⟩
  · intro B d a
    have j := f _ (Nat.le_max_left _ _) (u B d a)
    omega
  · intro B d a
    have j := g _ (Nat.le_max_left _ _) (w B d a)
    omega

theorem initial (hk : 3≤k) (tag : Nat → Fin k) (p : 0<n) :
    pair tag n 0 (2*(k-1)) := by
  rw [show 2*(k-1)=k-1+k-1 by omega]
  apply collect hk tag (k-1)
  intro a
  refine ⟨fun _ => a,fun _ h => by omega,rfl,?_⟩
  intro B r v
  have u := height B p (fun _ => Nat.zero_le _)
  rw [Nat.max_eq_right (by omega),r _ (by omega),v _ (by omega)]

/-- If the runner-up can end one early at the next stage, that
    address must carry x. Then it is a second copy of x inside
    every other tight block, displacing the earliest possible exit. -/
theorem advance (hk : 3≤k) {tag : Nat → Fin k} {b}
    (room : t+1 < n) (h : pair tag n t b) :
    pair tag n (t+1) (b+2*(k-1)) := by
  obtain ⟨x,y,ne,first,secondBest⟩ := h
  let lo := b+k-1
  let effective := fun z => if z=lo ∧ tag (lo-1)=x then x else tag z
  rw [show b+2*(k-1)=lo+k-1 by unfold lo;omega]
  apply collect hk effective lo
  intro a
  by_cases e : a=x
  · subst a
    apply roll secondBest x ne.symm
    intro B r _ current prev
    let z := B.site (t+1) (B.edge (t+1))
    have u : tag z=x := (r _ (by omega) _).trans current
    have v : lo-1≤z := by
      have := Gap.room B room
      unfold z lo
      omega
    change effective (max lo z)=x
    by_cases low : z<lo
    · have q : z=lo-1 := by omega
      simp [effective,Nat.max_eq_left (Nat.le_of_lt low),← q,u]
    rw [Nat.max_eq_right (Nat.le_of_not_gt low)]
    unfold effective
    split <;> solve | rfl | exact u
  · apply roll first a (Ne.symm e)
    intro B r prev current lower
    let z := B.site (t+1) (B.edge (t+1))
    have lab : tag z=a := (r _ (by omega) _).trans current
    have u : B.site t (B.edge t)+k ≤ z+1 := Gap.room B room
    have minZ : lo≤z := by unfold lo;omega
    change effective (max lo z)=a
    rw [Nat.max_eq_right minZ]
    unfold effective
    split
    · rename_i bad
      have firstAt := bad.1
      have v : B.site t (B.edge t) < lo-1 := by unfold lo at *;omega
      have w : lo-1 ≤ B.site (t+1) (B.edge (t+1)) := by change lo-1≤z;omega
      have g : B.site t (B.edge t)+k ≤ z :=
        repeat_cost r room v w (bad.2.trans prev.symm)
      unfold lo at *
      omega
    exact lab

theorem ladder (hk : 3≤k) (tag : Nat → Fin k) (l : t<n) :
    pair tag n t ((t+1)*(2*(k-1))) := by
  induction t with
  | zero => rw [Nat.one_mul]; exact initial hk tag l
  | succ t ih =>
    rw [Nat.succ_mul (t+1)]
    exact advance hk l (ih (by omega))

end Chase
