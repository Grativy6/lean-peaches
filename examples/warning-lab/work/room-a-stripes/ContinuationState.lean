import ReflectLoss
import QuadraticFork
import ContinuationValue

noncomputable section
namespace Stripes.Continue
open Center Frequency Density Moments Seeds Run
open Window.Settling (cleared)

variable {k a n p d N l r x h : ℕ}

/-- The starting split keeps both places in the right child. -/
structure Transfer (k a n p d : ℕ) : Prop where
  shape : Shape a n p
  seed : Seed k a d
  triple : symbol k (a+2^d) (d+1)=3

def baseOrder (d p : ℕ) := 2*d-p-1

theorem Transfer.terms (t : Transfer k a n p d) :
    7 ≤ d ∧ p < d ∧ d=Run.level k a p ∧ Qualifies k a p := by
  obtain ⟨le,eq,paid⟩ := (t.shape.criterion t.seed.1).mp t.seed
  have low := t.shape.size.2.2
  have high := t.shape.length
  have gap := t.shape.gap
  have large := t.shape.mature k
  refine ⟨?_,by omega,eq,le,paid⟩
  unfold Run.level Run.cost at eq
  omega

theorem Transfer.keep (t : Transfer k a n p d) : loss (cleared k) a d=0 :=
  ((Reflection.right_three t.shape t.seed.1).mp t.triple).2

theorem Transfer.price (t : Transfer k a n p d) :
    Run.cost k a=baseOrder d p ∧ Run.width k a p=d-2 := by
  obtain ⟨late,cheap,eq,one⟩ := t.terms
  have side : Run.cost k a+p+1=2*d := by
    by_contra bad
    have first : Odd (Run.cost k a+p+1) := by
      refine ⟨d,?_⟩
      unfold Run.level at eq
      omega
    have yes := t.shape.direct one.1 one.2 (Or.inl first)
    rw [← eq,t.keep] at yes
    contradiction
  unfold baseOrder Run.width
  omega

theorem Transfer.move (t : Transfer k a n p d) (same : k%2^d=l%2^d) :
    Transfer l a n p d := by
  obtain ⟨other,_,drop⟩ := Reflection.same_place t.shape t.seed same
  exact ⟨t.shape,other,(Reflection.right_three t.shape t.seed.1).mpr ⟨other,drop.trans t.keep⟩⟩

theorem Transfer.reflect (t : Transfer k a n p d) (pair : Reflection.Paired a d k l) :
    Transfer l a n p d := by
  obtain ⟨left,_,right⟩ := Reflection.reflect t.shape t.seed.1 pair
  exact ⟨t.shape,left.mp t.seed,right.mp t.triple⟩

theorem Transfer.parent (t : Transfer k a n p d) (cover : tri (d+1) ≤ N)
    (small : N < 2^d) :
    a ≤ min k N ∧ ∃ s,
      Layer (rest a d (min k N)) s 0 ∧
      Layer (onDisk a d (segment k (min k N))) (s+baseOrder d p) 2 := by
  obtain ⟨late,cheap,_,one⟩ := t.terms
  obtain ⟨low,_⟩ := turn_data (by omega) t.seed.1 t.seed.2.2
  have fit := le_min one.1 ((le_min_iff.mp low).2.trans cover)
  obtain ⟨h,s,top,unit,_,le⟩ := shorten_one t.seed.1 fit small
    ((tri_mono (Nat.le_succ _)).trans cover)
  have part := (full_links (by omega) small fit top unit le).2
  rw [t.seed.2.1] at top
  have hit := exact_unscale ((part 2 (by decide) (by decide)).top (coeff_top top))
  have c := t.shape.second (one.2.of_le (t.shape.restrictions k).1)
  have price := hit.unique c
  refine ⟨fit,s,unit,?_⟩
  rwa [show s+baseOrder d p=h by unfold baseOrder;omega]

/-- Once the short cutoff is below the first positive right address
    there are no interpolation samples in those disks. -/
theorem empty_index (lo : x < 2^h) (before : N < x) (cap : tri h ≤ N) (k : ℕ) :
    degree2 (onDisk x h (segment k (min k N)))+1=symbol k x h := by
  obtain ⟨_,_,layer,_,count⟩ := Moments.short lo cap k
  rw [show samples (min k N) x h=0 by rw [samples,ite_eq_right (by omega)],add_zero] at count
  rwa [layer.degree]

end Stripes.Continue
