import Cost
namespace Clues
open TwoCovers ThreeCovers

def paired (m : Nat) (p : Mask) := ∀ t, 2*t+2 < m → p (2*t+1) = p (2*t+2)
variable {m n t h i s : Nat} {p q : Mask}

theorem alternates (s t : Nat) (o : i%2=1) :
    asN (other s 0 i (2*t+1)) + asN (other s 0 i (2*t+2)) = 1 := by
  unfold other Sale parity plus passed asN
  simp only [decide_eq_true_eq,ite_eq_right (show ¬i≤0 by omega)]
  (repeat' split) <;> omega

theorem pair_count (s : Nat) (h : paired (2*t+1) p) (o : i%2=1) :
    2 * diff (2*t+1) p s 0 i + asN (p 0) = Width (2*t+1) p := by
  induction t with
  | zero =>
    have z : other s 0 i 0 = false := by simp [other]
    change 2*(0+asN (p 0 && other s 0 i 0))+asN (p 0)=0+asN (p 0)
    rw [z,Bool.and_false];simp [asN]
  | succ t ih =>
    have prev := ih (fun j L => h j (by omega))
    have same := h t (by omega)
    have a := alternates s t o
    rw [show 2*(t+1)+1=2*t+1+1+1 by omega]
    unfold diff at *
    rw [count_step,count_step,count_step (2*t+1+1) p,count_step (2*t+1) p]
    change 2*(Width (2*t+1) _ + asN (p (2*t+1) && other s 0 i (2*t+1)) +
      asN (p (2*t+2) && other s 0 i (2*t+2)))+asN (p 0) = _
    rw [same]
    cases e : p (2*t+2) <;> simp only [Bool.false_and,Bool.true_and,show asN false=0 from rfl, show asN true=1 from rfl] <;> omega

theorem restored {i : Nat} (I : m ≤ i) (p : Mask) (s : Nat) :
    diff m p s 0 i = diff m p s 0 m := by
  unfold diff Width
  apply equal
  intro j J
  have e : other s 0 i j = other s 0 m j := by
    unfold other Sale parity plus passed
    rw [ite_eq_right (by omega : ¬i≤j),ite_eq_right (by omega : ¬i≤0),
      ite_eq_right (by omega : ¬m≤j),ite_eq_right (by omega : ¬m≤0)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  simp only [rivals,e]

theorem paired_bound (s : Nat) (A : p 0 = true) (P : paired (2*t+1) p)
    (W : Width (2*t+1) p=2*h+1) (i : Nat) :
    h ≤ diff (2*t+1) p s 0 i ∧ diff (2*t+1) p s 0 i ≤ h+1 := by
  have allOdd (j : Nat) (e : j%2=1) : diff (2*t+1) p s 0 j=h := by
    have := pair_count s P e
    rw [A,show asN true=1 from rfl] at this
    omega
  by_cases E : i%2=1
  · rw [allOdd i E];omega
  by_cases outside : 2*t+1≤i
  · rw [restored outside,allOdd _ (by omega)];omega
  by_cases z : i=0
  · subst i
    have side := two_sides (2*t+1) p s 0
    rw [allOdd 1 (by decide)] at side
    have eq : Width (2*t+1) (away p 0)+1 = Width (2*t+1) p := by
      have v := at_mark (2*t+1) 0
      rw [ite_eq_left (by omega : 0<2*t+1)] at v
      change sum (2*t+1) _ + 1 = sum (2*t+1) _
      refine (congrArg (fun x => sum (2*t+1) (fun j => asN (away p 0 j)) + x) v.symm).trans ?_
      rw [← sum_add]
      apply equal
      intro j _
      by_cases d : j=0
      · subst j;simp [away,mark,A,asN]
      · simp [away,mark,d]
    omega
  · have prev := move (2*t+1) s (i-1) p (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1≤i),allOdd (i-1) (by omega),
      ite_eq_right (by omega : ¬(i-1)%2=0),ite_eq_left (by omega : (i-1)%2=1)] at prev
    unfold asN at prev
    split at prev <;> omega

theorem give (s : Nat) (A : p 0=true) (P : paired (2*t+1) p)
    (W : Width (2*t+1) p=2*h+1) (size : 2*t+1 ≤ m)
    (sub : ∀ i<2*t+1, p i=true → q i=true) : strong m h s 0 q := by
  have more (r : Mask) : Width (2*t+1) (Join p r) ≤ Width m (Join q r) := by
    have lo : Width (2*t+1) (Join p r) ≤ Width (2*t+1) (Join q r) := by
      apply le
      intro j J
      have := sub j J
      unfold Join andBit asN
      cases a : p j <;> cases b : q j <;> cases r j <;> simp_all
    apply Nat.le_trans lo
    clear sub lo
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases e : 2*t+1=m+1
      · rw [e];omega
      have g := ih (by omega)
      rw [count_step m (Join q r)];omega
  constructor
  · intro i _
    exact Nat.le_trans (paired_bound s A P W i).1 (more (other s 0 i))
  · intro i _
    have x := apart (2*t+1) p s 0 i
    have y := paired_bound s A P W i
    exact Nat.le_trans (show h ≤ Width (2*t+1) (matchesAt p s 0 i) by omega)
      (more (fun j => !other s 0 i j))
end Clues
