import Activity

/- A camera starts after k gaps with the count and b dates.
   A full record through the last gap and beyond resolves the
   entire suffix. Equality below is for every finite suffix.
   The constructed design also keeps every raw prefix through n. -/
noncomputable section
namespace Tape
open GapWord Calendar Activity Hidden Finset Pattern SplitTree Redirect
variable {k n b : ℕ} {μ : Tree} {s : Tree} {w : Rates}

def same (n k b : ℕ) (μ : Tree) (w : Rates) :=
  ∀ (u : Word) (j : Key), (∑ p ∈ box n k b j, μ (u++p)) =
    ∑ p ∈ box n k b j, weight w (u++p)

theorem neutral (h : Split n s) {A : Finset Word}
    (sz : ∀ p ∈ A, p.length=n) (zero : ∑ p ∈ A, s p=0)
    (u : Word) : (∑ p ∈ A, bias n s (u++p))=0 := by
  induction u with
  | nil => exact sum_eq_zero fun p m => before h p (sz _ m).le
  | cons e u ih =>
    have size (p : Word) (m : p∈A) : (u++p).length=u.length+n := by
      rw [List.length_append,sz _ m]
    have z : (∑ p ∈ A, s (u++p))=0 := by
      by_cases t : u=[]
      · subst u;exact zero
      have g := List.length_pos_of_ne_nil t
      exact sum_eq_zero fun p m => h.here _ (by rw [size p m];omega)
    simp only [List.cons_append,bias,sum_add_distrib,← mul_sum,z,mul_zero,add_zero]
    by_cases c : u.length+n=n+1 ∧ e=false
    · exact sum_eq_zero fun p m => ite_eq_left ⟨(size p m).trans c.1,c.2⟩
    exact (sum_congr rfl fun p m => ite_eq_right (by rwa [size p m])).trans ih

theorem invariant (h : Split n s) (w : Rates)
    (z : ∀ j, (∑ p ∈ box n k (b+1) j, s p)=0) :
    same n k (b+1) (tree n s w) w := by
  intro u j
  let A := box n k (b+1) j
  by_cases e : A=∅
  · simp [show box n k (b+1) j=∅ from e]
  obtain ⟨p,a⟩ := ne_empty_iff_nonempty.mp e
  obtain ⟨i,t⟩ := box_iff.mp a
  have eq (q : Word) (m : q∈A) :
      quota n w (u++q)=quota n w (u++p) := by
    obtain ⟨l,d⟩ := box_iff.mp m
    have link := Calendar.same (l.trans i.symm) (d.trans t.symm)
    have y : last (u++q)=last (u++p) := congrArg Prod.fst (Watch.extend (l.trans i.symm) link u)
    rw [quota,quota,weight,weight,y,List.length_append,List.length_append,l,i]
  have g : (∑ q ∈ A, bias n s (u++q)*quota n w (u++q)) =
      ∑ q ∈ A, bias n s (u++q)*quota n w (u++p) :=
    sum_congr rfl fun q m => by rw [eq q m]
  have d := neutral h (fun _ m => (box_iff.mp m).1) (z j) u
  simp only [tree,sum_add_distrib]
  change (∑ p ∈ A, weight w (u++p)) + (∑ q ∈ A, bias n s (u++q)*quota n w (u++q)) = _
  rw [g,← sum_mul,d,zero_mul,add_zero]

end Tape
