import Projection

/- Start all controllers in a common state at the observed gap.
   Even a very rich state updated by the subsequent hold/change
   symbols cannot separate the first two splits within a cell. -/
noncomputable section
namespace Fresh
open GapWord Masks Pattern Flow Hidden Projection Device Earned
variable {S : Type} {m : Box S} {μ : Tree} {w : Rates} {N D : ℕ}

def drives (m : Box S) (μ : Tree) (N : ℕ) :=
  ∀ p : Word, p.length=N → ∀ u : Word,
    μ (true :: (u++p)) = m.output (run m u) (clocks (u++p)) * μ (u++p)

theorem first (g : drives m μ N) : localAt μ N := by
  intro p _
  refine ⟨m.output m.init (clocks p),?_⟩
  intro q l e
  rw [← e]
  exact g q l []

theorem same_head {p q : Word} {e d : Bool} (l : p.length=q.length)
    (a : clocks (e::p)=clocks (d::q)) : e=d := by
  have f : GapWord.last (e::p)=GapWord.last (d::q) := congrArg Prod.fst a
  have x := in_range p
  have y := in_range q
  cases d <;> cases e <;> simp [GapWord.last] at * <;> omega

theorem second (g : drives m μ N) : localAt μ (N+1) := by
  rintro (_|⟨e,p⟩) l
  · simp at l
  refine ⟨m.output (run m [e]) (clocks (e::p)),?_⟩
  rintro (_|⟨d,q⟩) t a
  · simp at t
  simp only [List.length_cons,Nat.succ.injEq] at l t
  have eq := same_head (t.trans l.symm) a
  subst d
  rw [← a]
  exact g q t [e]

theorem frozen (h : Shows μ w) {n : ℕ} (gone : w (n+1) (n+1)=0) : localAt μ n := by
  intro u _
  refine ⟨0,fun v l _ => ?_⟩
  have le := present h (true::v)
  rw [weight,List.length_cons,GapWord.last,l,gone,mul_zero] at le
  rw [zero_mul]
  exact le_antisymm le (h.nonneg _)

theorem final (h : Shows μ w) (a : optimal w 0 N D) : localAt μ (N+2) := by
  intro u _
  by_cases q : GapWord.last u=0
  · refine ⟨1/2,?_⟩
    intro v l e
    have f : GapWord.last v=0 := (congrArg Prod.fst e).trans q
    have z : changes v≤0 := (count_le v).trans_eq f
    rw [low h _ (by simp [changes,z] : changes (true::v)≤1),low h v (by omega),
      weight,weight,GapWord.last,List.length_cons,l,f]
    exact (Realize.ordinary a).2.2.1 0 (by omega)
  refine ⟨1,?_⟩
  intro v l e
  have f : GapWord.last v≠0 := fun g => q ((show GapWord.last v=GapWord.last u from
    congrArg Prod.fst e).symm.trans g)
  have zero := present h (false::v)
  have r := in_range v
  rw [weight,List.length_cons,GapWord.last,l,Endpoints.at_first (ends a) (by omega),
    ite_eq_right f,mul_zero] at zero
  linarith only [zero,h.nonneg (false::v),h.fork v]

theorem all (h : Shows μ w) (a : optimal w 0 N D)
    (f : localAt μ N) (s : localAt μ (N+1)) (n : ℕ) (le : N≤n) :
    localAt μ n := by
  by_cases o : n=N
  · rwa [o]
  by_cases p : n=N+1
  · rwa [p]
  by_cases q : n=N+2
  · rw [q]; exact final h a
  exact frozen h ((final_change a).2.2 n (by omega))

theorem scaled (h : Shows μ w) (a : optimal w 0 N D)
    (f : localAt μ N) (s : localAt μ (N+1)) (p : Word) (l : p.length=N) (u : Word) :
    μ (u++p) = (μ p / weight w p) * weight w (u++p) := by
  induction u with
  | nil =>
    have pos : 0 < weight w p := Maximin.open_before a.1.1 (final_change a).2.1
      (show p.length<N+0+3 by omega) _ (in_range p)
    simp [div_mul_cancel₀ _ pos.ne']
  | cons d u ih =>
    exact propagate h a.1.1 (u++p)
      (all h a f s _ (by rw [List.length_append,l];omega)) _ ih d

end Fresh
