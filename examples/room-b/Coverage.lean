import Reset

/- Whole cases and coverage, after a shared restart, pin the entire
   distribution. The price of a collision is paid on actual histories. -/
noncomputable section
namespace Coverage
open GapWord Pattern Flow Hidden Projection Device Earned Fresh TruePair Loss Reset Masks Finset
variable {μ : Tree} {w : Rates} {N D k n : ℕ}

def full (μ : Tree) (n : ℕ) := ∀ p : Word, p.length=n → 0<μ p

theorem earlier (h : Shows μ w) (le : n≤k) (c : Hidden.counted μ k D) :
    Hidden.counted μ n D := by
  induction k, le using Nat.le_induction with
  | base => exact c
  | succ k _ ih =>
    apply ih
    refine ⟨c.1,fun p l => ?_⟩
    obtain ⟨u,x⟩ := c.2 (false::p) (by simp [l])
    obtain ⟨v,y⟩ := c.2 (true::p) (by simp [l])
    exact ⟨u+v,by rw [h.fork p,mul_add,x,y,Nat.cast_add]⟩

theorem batches (h : Shows μ w) (a : optimal w 0 N D) (t : firstTwo μ N)
    (c : Hidden.counted μ (N+3) D) (p : Word) (l : p.length=N) :
    ∃ j : ℕ, μ p = j * weight w p := by
  let u := swap 1 true
  obtain ⟨j,x⟩ := c.2 (u++p) (by rw [List.length_append,Futures.length,l];omega)
  have eq := (original a).2.2 _ ((in_range p).trans_eq l)
  have v : (D:ℝ)*weight w p=if GapWord.last p=0 then 5 else 4 := by rw [weight,l,eq]
  refine ⟨j,?_⟩
  calc
    μ p = (if GapWord.last p=0 then 5 else (4:ℝ)) * μ (u++p) := (share h a t p l true).symm
    _ = (D*μ (u++p)) * weight w p := by rw [← v];ring
    _ = _ := by rw [x]

theorem at_reset (h : Shows μ w) (a : optimal w 0 N D) (t : firstTwo μ N)
    (c : Hidden.counted μ (N+3) D) (alive : full μ N) (p : Word) (l : p.length=N) :
    μ p=weight w p := by
  let S := fibre N (GapWord.last p) (changes p)
  have inS : p ∈ S := (member _ _ _ _).mpr ⟨l,rfl,rfl⟩
  have lowBound : ∀ v ∈ S, weight w v ≤ μ v := by
    intro v g
    have e := ((member _ _ _ _).mp g).1
    obtain ⟨j,s⟩ := batches h a t c v e
    have ne : j≠0 := fun z => (alive _ e).ne' (by rw [s,z,Nat.cast_zero,zero_mul])
    rw [s]
    exact le_mul_of_one_le_left (paid a.1.1 v) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne)
  have inR := (in_range p).trans_eq l
  have sum : (∑ v ∈ S, weight w v)=∑ v ∈ S, μ v :=
    ((canonical a.1.1).totals _ _ _ inR).trans (h.totals _ _ _ inR).symm
  exact ((sum_eq_sum_iff_of_le lowBound).mp sum _ inS).symm

theorem all_iff (h : Shows μ w) (a : optimal w 0 N D) (t : firstTwo μ N)
    (c : Hidden.counted μ (N+3) D) : μ=weight w ↔ full μ N := by
  have pos (p : Word) (l : p.length=N) : 0 < weight w p :=
    Maximin.open_before a.1.1 (final_change a).2.1 (show p.length<N+0+3 by omega)
      _ (in_range p)
  constructor
  · rintro rfl;exact pos
  intro alive
  have atN := at_reset h a t c alive
  have back (d : ℕ) (v : Word) (l : v.length+d=N) : μ v=weight w v := by
    induction d generalizing v with
    | zero => exact atN v l
    | succ d ih =>
      rw [h.fork v,cylinder a.1.1 v,ih (false::v) (by simp;omega),ih (true::v) (by simp;omega)]
  funext v
  rcases le_total v.length N with le|le
  · exact back (N-v.length) v (by omega)
  let i := v.length-N
  have length : (v.drop i).length=N := by rw [List.length_drop];unfold i;omega
  have eq := scaled h a t.1 t.2 _ length (v.take i)
  rwa [atN _ length,div_self (pos _ length).ne',one_mul,List.take_append_drop] at eq

end Coverage
