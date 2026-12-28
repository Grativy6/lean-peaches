import Sales
namespace Clues
open TwoCovers ThreeCovers

def sole (m d a : Nat) (f : Album) :=
  a<m ∧ ∀ j<m, Keep d f d j=true ↔ j=a
def protect (stronger : Bool) (m h s a : Nat) (p : Mask) :=
  if stronger then strong m h s a p else safe m h s a p
def leaks (stronger : Bool) (m d h s a : Nat) (f : Album) :=
  sole m d a f ∧ ∀ i<d, protect stronger m h s a (Keep d f i)
def can (stronger : Bool) (m d h s b : Nat) :=
  ∃ a f, leaks stronger m d h s a f ∧ Limit m d b f
def group (d a : Nat) (f : Album) (i : Nat) := away (Keep d f i) a

variable {e : Bool} {m d h s a i j t : Nat} {f : Album}
theorem weak {p : Mask} (x : protect e m h s a p) : safe m h s a p := by
  cases e
  · exact x
  · exact x.1

theorem remains (l : sole m d a f) (i : Nat) :
    Keep d f i a=true := by
  have t := (all_iff d f a).mp ((l.2 a l.1).mpr rfl)
  exact (keep_iff ..).mpr (fun k e _ => t k e)

theorem omitted (l : sole m d a f) (J : j<m)
    (p : Keep d f i j=true) (ne : j≠a) : f i j=false := by
  have h := (keep_iff ..).mp p
  cases eq : f i j with
  | false => rfl
  | true =>
    apply False.elim
    apply ne
    apply (l.2 j J).mp
    apply (all_iff ..).mpr
    intro k K
    by_cases z : k=i
    · exact z.symm ▸ eq
    exact h k K z

theorem single_group (l : sole m d a f) (J : j<m)
    (p : group d a f i j=true) (q : group d a f t j=true) (I : i<d) : i=t := by
  simp only [group,away,Bool.and_eq_true_iff,decide_eq_true_eq] at p q
  by_cases u : i=t
  · exact u
  have v := omitted l J p.1 p.2
  have y := (keep_iff ..).mp q.1 i I u
  rw [v] at y
  contradiction

theorem use_group (L : leaks e m d h s a f) (I : i<d) :
    2*h ≤ Width m (group d a f i) := missing L.1.1 (weak (L.2 i I))

def rivalMass (d a : Nat) (f : Album) (skip i j : Nat) :=
  if i=skip then 0 else asN (group d a f i j)

theorem pack (L : leaks e m d h s a f)
    (u : Nat) (p : Mask) (actual : p a=true)
    (includes : ∀ i<d, i≠u → ∀ j<m, group d a f i j=true → p j=true) :
    1 + d*(2*h) ≤ Width m p + (if u<d then 2*h else 0) := by
  let g := rivalMass d a f u
  have each (k : Nat) (K : k<d) :
      2*h ≤ sum m (g k) + (if k=u then 2*h else 0) := by
    unfold g rivalMass
    by_cases eq : k=u
    · rw [ite_eq_left eq];omega
    · simp only [ite_eq_right eq,Nat.add_zero]
      exact use_group L K
  have point (j : Nat) (J : j<m) :
      mark a j + sum d (fun k => g k j) ≤ asN (p j) := by
    have gt (k : Nat) (pos : 0<g k j) : k≠u ∧ group d a f k j=true := by
      unfold g rivalMass asN at pos
      by_cases z : k=u
      · simp [z] at pos
      · refine ⟨z,?_⟩
        cases h0 : group d a f k j <;> simp [z,h0] at *
    by_cases eq : j=a
    · subst j
      have n : sum d (fun i => g i a) ≤ d*0 := by
        apply upper
        intro k _
        simp [g,rivalMass,group,away,asN]
      simp [actual,mark,asN]
      omega
    · rw [show mark a j=0 by simp [mark,eq],Nat.zero_add]
      apply single
      · intro k K;unfold g rivalMass asN; split <;> (try split) <;> omega
      · intro i t I _ X Y
        exact single_group L.1 J (gt _ X).2 (gt _ Y).2 I
      · intro k K
        by_cases high : 0<g k j
        · have b := includes k K (gt _ high).1 j J (gt _ high).2
          rw [b];unfold g rivalMass asN; split <;> (try split) <;> simp <;> omega
        · omega
  have packed := le point
  rw [sum_add,at_mark,ite_eq_left L.1.1,flip_sum] at packed
  have low := lower each
  rw [sum_add] at low
  have skip : sum d (fun i => if i=u then 2*h else 0) = if u<d then 2*h else 0 := by
    have z (r c : Nat) : sum r (fun i => if i=u then c else 0) = if u<r then c else 0 := by
      induction r with
      | zero => rfl
      | succ r ih => rw [add,ih];split <;> split <;> split <;> omega
    exact z d (2*h)
  unfold Width
  change 1 + d*(2*h) ≤ sum m (fun i => asN (p i)) + _
  omega

theorem limits (L : leaks e m d h s a f) :
    1+d*(2*h) ≤ m ∧ ∀ i<d, 1+d*(2*h) ≤ Width m (f i)+2*h := by
  constructor
  · have y := pack L d (fun _ => true) rfl (fun _ _ _ _ _ _ => rfl)
    have u : Width m (fun _ => true)=m := by
      change sum m (fun _ => 1)=m
      simpa using const m 1
    rw [u,ite_eq_right (Nat.lt_irrefl d)] at y;omega
  · intro i I
    have t := (all_iff d f a).mp ((L.1.2 a L.1.1).mpr rfl)
    have b := pack L i (f i) (t i I) (fun k _ ne j _ p =>
      (keep_iff ..).mp (Bool.and_eq_true_iff.mp p).1 i I (Ne.symm ne))
    rwa [ite_eq_left I] at b
end Clues
