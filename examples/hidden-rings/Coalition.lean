import DateCost

/- Pool records on the *same* underlying history. The observer list
   may be infinite. Any finite experiment can use every record whose
   start has arrived, and test any property determined by those records. -/
noncomputable section
namespace Coalition
open GapWord Hidden Pattern Finset Masks Camera Calendar Actual HiddenPolicy

abbrev Crew := ℕ → ℕ → Prop

def same (S : Crew) (t : ℕ) (x y : Word) :=
  ∀ k m, S k m → 0<m → k≤t → record m (t-k) x=record m (t-k) y

def uses (S : Crew) (t : ℕ) (f : Word → Bool) :=
  ∀ x y : Word, x.length=t → y.length=t → same S t x y → f x=f y

def pooled (S : Crew) (μ : Tree) (w : Rates) :=
  ∀ t (test : Word → Bool), uses S t test →
    (∑ p ∈ words t with test p, μ p) = ∑ p ∈ words t with test p, weight w p

def possible (S : Crew) (n : ℕ) (w : Rates) (D : ℕ) :=
  ∃ μ, compatible n w (n+1) D μ ∧ reads (n+2) μ ∧ pooled S μ w

variable {S T : Crew} {w : Rates} {μ : Tree} {n k m D : ℕ}

theorem individual (h : pooled S μ w) (j : S k m) (l : 0<m) :
    agreesAfter k m μ w := by
  intro u d
  let t := u.length+k
  let p := fun x : Word => decide (record m (t-k) x=(u,d))
  have f : uses S t p := by
    intro x y _ _ e
    simp only [p,e k m j l (by unfold t;omega)]
  have a := h t p f
  have g : {x ∈ words t | p x}=Activity.box t k m (u,d) := by
    ext x
    simp only [p,mem_filter,membership,decide_eq_true_eq,Activity.box_iff]
  rw [g,as_cell u (by rfl : u.length+k=t),sum_image,sum_image] at a
  · exact a
  · exact fun _ _ _ _ e => List.append_cancel_left e
  exact fun _ _ _ _ e => List.append_cancel_left e

theorem fewer (s : ∀ k m, S k m → 0<m → T k m) (h : pooled T μ w) :
    pooled S μ w := by
  intro t f test
  apply h t f
  exact fun x y a b sameAs => test x y a b (fun i j z p => sameAs i j (s i j z p) p)

def solo (n : ℕ) (w : Rates) (D : ℕ) : Crew := fun k m => Arrival.possible k m n w D

theorem necessary (a : TwoEnds.present w (n+1) D) (p : possible S n w D) :
    design n w (n+1) D ∧ ∀ k m, S k m → 0<m → solo n w D k m := by
  obtain ⟨μ,x,r,g⟩ := p
  exact ⟨⟨a,μ,x,r⟩,fun _ _ b u => ⟨μ,x,r,individual g b u⟩⟩

end Coalition
