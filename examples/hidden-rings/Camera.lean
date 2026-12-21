import MemoryDistance

/- Start the camera after gap k and record the count and m most
   recent change dates. Continue for an arbitrary finite duration.
   Knowing the count at each gap determines the entire next suffix. -/
noncomputable section
namespace Camera
open GapWord Masks Hidden Pattern Calendar Finset
abbrev ShowKey := ℕ × List ℕ
variable {k n b : ℕ} {w : Rates} {μ : Tree}

def cell (k m : ℕ) (d : ShowKey) := (words k).filter (fun p => display m p=d)

theorem in_cell {p : Word} {d : ShowKey} :
    p∈cell k b d ↔ p.length=k ∧ display b p=d := by
  simp [cell,membership]

def agreesAfter (k m : ℕ) (μ : Tree) (w : Rates) :=
  ∀ (t : Word) d, (∑ p ∈ cell k m d, μ (t++p)) =
    ∑ p ∈ cell k m d, weight w (t++p)

theorem fixed (c : agreesAfter k b μ w) {p : Word} (l : p.length=k)
    (s : changes p≤b) (u : Word) : μ (u++p)=weight w (u++p) := by
  have e : cell k b (display b p)={p} := by
    ext q
    rw [in_cell,mem_singleton]
    constructor
    · rintro ⟨t,h⟩
      rw [display,display,Prod.mk.injEq] at h
      exact identified (t.trans l.symm) h (h.1.le.trans s)
    exact fun h => by subst q;exact ⟨l,rfl⟩
  have a := c u (display b p)
  rwa [e,sum_singleton,sum_singleton] at a

theorem split_sum (n a : ℕ) (F : Word → ℝ) :
    (∑ p ∈ words (n+a), F p)=∑ u ∈ words a,∑ q ∈ words n, F (u++q) := by
  have diff (j : ℕ) : Disjoint ((words j).image (List.cons false))
      ((words j).image (List.cons true)) := by
    rw [disjoint_left]
    intro x l m
    obtain ⟨q,g,rfl⟩ := mem_image.mp l
    simp at m
  induction a generalizing F with
  | zero => simp [words]
  | succ a ih =>
    rw [← Nat.add_assoc]
    simp only [words,sum_union (diff (n+a)),sum_union (diff a)]
    simp only [sum_image (injective false).injOn,sum_image (injective true).injOn]
    rw [ih (fun x => F (false::x)),ih (fun x => F (true::x))]
    rfl

theorem as_cell (u : Word) (l : u.length+k=n) (d : ShowKey) :
    Activity.box n k b (u,d)=(cell k b d).image (u++·) := by
  have a : n-k=u.length := by omega
  ext p
  rw [Activity.box_iff,mem_image]
  constructor
  · rintro ⟨t,h⟩
    rw [record,Prod.mk.injEq] at h
    refine ⟨p.drop (n-k),in_cell.mpr ⟨by rw [List.length_drop];omega,h.2⟩,?_⟩
    rw [← h.1,List.take_append_drop]
  rintro ⟨q,m,rfl⟩
  obtain ⟨r,g⟩ := in_cell.mp m
  exact ⟨by rw [List.length_append,r,l],by rw [record,a,List.take_left,List.drop_left,g]⟩

theorem from_tape (le : k≤n) (g : Tape.same n k b μ w)
    (before : ∀ p : Word, p.length≤n → μ p=weight w p) :
    agreesAfter k b μ w := by
  intro u d
  by_cases t : u.length+k≤n
  · exact sum_congr rfl fun p a => before _ (by rw [List.length_append,(in_cell.mp a).1];exact t)
  let y := u.length+k-n
  have len : (u.drop y).length+k=n := by rw [List.length_drop];unfold y;omega
  have z := g (u.take y) (u.drop y,d)
  rw [as_cell _ len,sum_image,sum_image] at z
  · simpa only [← List.append_assoc,List.take_append_drop] using z
  · exact fun _ _ _ _ e => List.append_cancel_left e
  exact fun _ _ _ _ e => List.append_cancel_left e

theorem to_tape (le : k≤n) (g : agreesAfter k b μ w) :
    Tape.same n k b μ w := by
  rintro u ⟨t,d⟩
  by_cases l : t.length+k=n
  · rw [as_cell _ l,sum_image,sum_image]
    · simpa only [List.append_assoc] using g (u++t) d
    · exact fun _ _ _ _ e => List.append_cancel_left e
    exact fun _ _ _ _ e => List.append_cancel_left e
  have e : Activity.box n k b (t,d)=∅ := by
    apply eq_empty_of_forall_notMem
    intro p m
    obtain ⟨j,r⟩ := Activity.box_iff.mp m
    rw [record,Prod.mk.injEq] at r
    have q := congrArg List.length r.1
    rw [List.length_take] at q
    omega
  rw [e,sum_empty,sum_empty]

end Camera
