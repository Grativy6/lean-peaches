import PublicAnswer

/- Threshold paths are ordered, even when the final labels are not.
   A comparison to a reference path can reveal a fact removed from
   the last label. Only the list of true/false answers is used. -/
noncomputable section
namespace PublicTrail
open Five Skip ProbeTree Tracks PublicAnswer

def earlier : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | x::xs, y::ys => if x = y then earlier xs ys else y

theorem sorted {x y : ℝ} (p : Test) (xy : x ≤ y) (hx : bit p x = true) :
    bit p y = true :=
  decide_eq_true ((show p.mark < x from of_decide_eq_true hx).trans_le xy)

variable {α : Type}

theorem between (t : ProbeTree.Tree α) {x y z : ℝ} (l : x ≤ y) (r : y ≤ z)
    (same : trail t x = trail t z) : trail t x = trail t y := by
  induction t with
  | leaf => rfl
  | ask p a b L R =>
    simp only [trail,List.cons.injEq,ProbeTree.next] at same ⊢
    obtain ⟨s,k⟩ := same
    cases e : bit p x
    · have g := e.symm.trans s
      have q : bit p y = false := Bool.eq_false_iff.mpr
        (fun yes => Bool.noConfusion ((sorted p r yes).symm.trans g.symm))
      simp [q]
      exact L (by simpa [e,g.symm] using k)
    · have q := sorted p l e
      simp [q]
      exact R (by simpa [e,sorted p (l.trans r) e] using k)

theorem forward (t : ProbeTree.Tree α) {x y : ℝ} (h : x ≤ y)
    (d : trail t x ≠ trail t y) : earlier (trail t x) (trail t y) = true := by
  induction t with
  | leaf => exact False.elim (d rfl)
  | ask p a b L R =>
    cases s : bit p x
    · cases u : bit p y
      · simp [trail,ProbeTree.next,s,u,earlier] at d ⊢
        exact L d
      · simp [trail,ProbeTree.next,s,u,earlier]
    · have u := sorted p h s
      simp [trail,ProbeTree.next,s,u,earlier] at d ⊢
      exact R d

theorem backward (t : ProbeTree.Tree α) {x y : ℝ} (h : y ≤ x) :
    earlier (trail t x) (trail t y) = false := by
  induction t with
  | leaf => rfl
  | ask p a b L R =>
    cases u : bit p y
    · cases s : bit p x <;> simp [trail,ProbeTree.next,s,u,earlier,L]
    · have s := sorted p h u
      simp [trail,ProbeTree.next,s,u,earlier,R]

theorem bracket {a b x : ℝ} {m : Mask} (lo : region Cell.big a)
    (hi : region Cell.small b) (t : ProbeTree.Tree α) (e : trail t a ≠ trail t b)
    (sk : m ≠ normal) (s : Which.interval m x) :
    earlier (trail t a) (trail t x) = m.no16 := by
  change 0.4174002 ≤ a ∧ a ≤ 0.4174343 at lo
  change 0.4178132 ≤ b ∧ b ≤ 0.4178473 at hi
  have large (u : 0.45 ≤ x) : earlier (trail t a) (trail t x) = true := by
    have l : a ≤ b := by linarith [lo.2,hi.1]
    have r : b ≤ x := by linarith [hi.2]
    exact forward t (l.trans r) (fun eq => e (between t l r eq))
  have small (u : x ≤ 0.4) : earlier (trail t a) (trail t x) = false :=
    backward t (by linarith [lo.1])
  rcases m with ⟨i,j⟩
  cases i <;> cases j
  · exact False.elim (sk rfl)
  · apply large;norm_num [Which.interval] at s;linarith
  · apply small;norm_num [Which.interval] at s;linarith
  · apply large;norm_num [Which.interval] at s;linarith

def distinguish (t : ProbeTree.Tree α) (path : List Bool) :=
  earlier (trail t (quiet normal true)) path

theorem extract {q : Mask → Bool → α} {t : ProbeTree.Tree α} (p : certified q t)
    (useful : q normal true ≠ q normal false) {x : ℝ} {m : Mask} {j : Bool}
    (skip : m ≠ normal) (h : run m j x) :
    distinguish t (trail t x) = m.no16 := by
  have e : trail t (quiet normal true) ≠ trail t (quiet normal false) := by
    intro eq
    have l := (p _ _ _ (quiet_ok normal true)).2.2
    have u := (p _ _ _ (quiet_ok normal false)).2.2
    exact useful (l.symm.trans ((same_trail t eq).1.trans u))
  have a : Which.interval m x := by
    obtain ⟨v,z,hv,hz,rfl⟩ := h
    exact Which.ranges (path m j hv hz).2
  exact bracket (within (quiet_ok normal true)) (within (quiet_ok normal false)) t e skip a

/-- The conditional reader meets the lower bound on raw disclosure.
    On the skipped cases its entire bit list depends only on bit 16. -/
theorem tight {x : ℝ} {m : Mask} {j : Bool} (skip : m ≠ normal) (h : run m j x) :
    trail held x = [m.no16,m.no16,m.no16] := by
  rw [held,map_trail,tape]
  obtain ⟨⟨a,_⟩,⟨b,_⟩,⟨c,_⟩,_⟩ := Menus.all_tests (within h)
  simp only [FixedList.bits,Menus.sourceMenu,List.map_cons,List.map_nil,a,b,c]
  rcases m with ⟨i,k⟩
  cases i <;> cases k <;> cases j <;> simp [normal,cell,Menus.index] at *

end PublicTrail
