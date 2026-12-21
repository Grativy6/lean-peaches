import SparseDates
import Tape

/- Allow a transfer only after the capacity of the remembered
   list of dates has been exceeded. The obstruction is sharp for
   every depth and every start up to two gaps before the end. -/
noncomputable section
namespace DatePrice
open GapWord Calendar Activity Hidden Finset Pattern Actual Arithmetic Redirect
open HiddenPolicy TwoEnds Continuations Align
variable {k n b D : ℕ} {μ : Tree} {w : Rates}

theorem expose {p : Word} (a : Tape.same n k b μ w) (l : p.length=n)
    (t : changes (p.drop (n-k))≤b) (u : Word) : μ (u++p)=weight w (u++p) := by
  have e : box n k b (record b (n-k) p)={p} := by
    ext q
    rw [box_iff,mem_singleton]
    exact ⟨fun g => (SparseDates.short p l t q g.1 g.2.symm).symm,
      fun z => by subst q;exact ⟨l,rfl⟩⟩
  have h := a u (record b (n-k) p)
  rwa [e,sum_singleton,sum_singleton] at h

theorem needed (cam : Tape.same n k (b+1) μ w) (l : k≤n)
    (live : 0<w (n+2) (n+2)) (good : reads (n+2) μ) :
    full (n+2) k b := by
  intro d lo hi div
  by_contra! z
  let x := repeatBlock (n+2) d
  have m : RingJob.marked x := valid lo hi
  have len : ((List.ofFn x).drop 2).length=n := by simp
  have few : changes (((List.ofFn x).drop 2).drop (n-k))≤b+1 := by
    rw [List.drop_drop,show 2+(n-k)=n+2-k by omega]
    exact (SparseDates.before (by omega) div (by omega)).trans
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0<d)).mpr z))
  have eq := expose cam len few ((List.ofFn x).take 2)
  rw [List.take_append_drop] at eq
  have hit : 0<μ (List.ofFn x) := by
    rw [eq]
    simpa only [weight,List.ofFn_succ,m.1,last,List.length_cons,List.length_ofFn] using live
  have e := (freedom.mp good) _ m hit _ (repeat_symmetry hi div)
  exact (show d≠0 by omega) (congrArg Fin.val e)

/-- Remember b extra dates besides the current date. Every supported
    mixed ring must be readable and all prefix masses stay unchanged. -/
def feasible (n k b : ℕ) (w : Rates) (D : ℕ) :=
  ∃ ν, compatible n w (n+1) D ν ∧ reads (n+2) ν ∧ Tape.same n k (b+1) ν w ∧
    (∀ p : Word, p.length≤n → ν p=weight w p)

theorem sharp (a : present w (n+1) D) (l : k≤n) :
    feasible n k b w D ↔ full (n+2) k b := by
  constructor
  · rintro ⟨μ,_,g,f,_⟩
    exact needed f l a.2.2.2 g
  intro g
  by_cases zero : n=0
  · subst n
    exact ⟨weight w,regular a (by decide),(Quantifiers.canonical_read a (by decide)).mpr
      Nat.prime_two,fun _ _ => rfl,fun _ _ => rfl⟩
  have odd : (n+2)%2=1 := by
    by_contra ne
    let d := (n+2)/2
    have eq : n+2=2*d := by unfold d;omega
    have bound := g d (by omega) (by omega) (Dvd.intro_left 2 eq.symm)
    rw [Nat.add_mul] at bound
    omega
  obtain ⟨c,v,t,y⟩ := cut g
  have low := v.trans l
  have h := WindowDeal.sound low t odd
  exact ⟨_,⟨keeps a.1 h,Redirect.units h a.2.1,split_works h a.2.2.2⟩,
    Movie.avoids h (WindowDeal.reject low t odd) w,
    Tape.invariant h w (Activity.net low t odd l v y),past h⟩

end DatePrice
