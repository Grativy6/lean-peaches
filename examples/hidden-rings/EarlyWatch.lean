import Movie

/- If k is before the second repetition of some proper block, use
   a ring with a single change per copy. At most one change is in
   the prefix seen by the first display. This makes the prefix exact. -/
noncomputable section
namespace EarlyWatch
open GapWord Hidden Pattern Finset Masks Watch WindowPeriod Actual
variable {k h d : ℕ} {μ : Tree} {w : Rates}

theorem sparse (p : Word) (low : changes p ≤ 1) :
    fibre p.length (last p) (changes p)={p} := by
  have inside := (member p p.length (last p) (changes p)).mpr ⟨rfl,rfl,rfl⟩
  have c : (fibre p.length (last p) (changes p)).card=1 := by
    rw [number _ _ _ (in_range p)]
    have u := count_le p
    rcases eq_or_lt_of_le low with t|t
    · rw [t] at u ⊢
      obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (show last p≠0 by omega)
      simp [e,ways]
    have e : changes p=0 := by omega
    have z : last p=0 := by
      rw [(empty_count p).mp e]
      exact congrArg Prod.fst (Device.alone _)
    rw [e,z];rfl
  obtain ⟨q,a⟩ := card_eq_one.mp c
  rw [a,mem_singleton] at inside
  rw [a,inside]

theorem fixed (cam : watches k μ w) {p : Word} (l : p.length=k)
    (low : changes p≤1) (u : Word) : μ (u++p)=weight w (u++p) := by
  subst k
  have g := cam u (last p) (changes p)
  rwa [sparse p low,sum_singleton,sum_singleton] at g

theorem exact_date {i : ℕ} (e : d∣h) (early : k<2*d) (enough : k≤h)
    (j : i<k) (hit : d ∣ h-k+i) : k-i=d := by
  have q := Nat.dvd_sub e hit
  rw [show h-(h-k+i)=k-i by omega] at q
  exact Nat.eq_of_dvd_of_lt_two_mul (by omega) q (by omega)

theorem at_most_one (p : Word) (unique : ∀ i j (l : i<p.length) (m : j<p.length),
    p[i]=true → p[j]=true → i=j) : changes p≤1 := by
  have eq := Actual.count p.get
  rw [List.ofFn_get] at eq
  rw [eq,Origin.changes,card_le_one_iff]
  intro i j x y
  exact Fin.ext (unique i j i.isLt j.isLt (mem_filter.mp x).2 (mem_filter.mp y).2)

theorem few (e : d∣h) (early : k<2*d) (enough : k≤h) :
    changes ((List.ofFn (Arithmetic.repeatBlock h d)).drop (h-k))≤1 := by
  apply at_most_one
  intro i j l m x y
  rw [List.getElem_drop,List.getElem_ofFn,Arithmetic.repeatBlock,decide_eq_true_eq] at x y
  rw [List.length_drop,List.length_ofFn] at l m
  have a := exact_date e early enough (by omega : i<k) (Nat.dvd_of_mod_eq_zero x)
  have b := exact_date e early enough (by omega : j<k) (Nat.dvd_of_mod_eq_zero y)
  omega

theorem exposed [NeZero h] (cam : watches k μ w) (live : 0<w h h)
    (low : 2≤d) (u : d<h) (e : d∣h) (early : k<2*d) : ¬ reads h μ := by
  have l : 2*d≤h := by
    obtain ⟨j,q⟩ := e
    have v : 2≤j := by
      by_contra! t
      rcases (show j=0 ∨ j=1 by omega) with g|g <;> simp [g] at q <;> omega
    exact (Nat.mul_comm _ _).le.trans ((Nat.mul_le_mul_left d v).trans_eq q.symm)
  have enough : k≤h := by omega
  let x := Arithmetic.repeatBlock h d
  have marked : RingJob.marked x := Arithmetic.valid low u
  have len : ((List.ofFn x).drop (h-k)).length=k := by
    rw [List.length_drop,List.length_ofFn];omega
  have actual := fixed cam len (few e early enough) ((List.ofFn x).take (h-k))
  rw [List.take_append_drop] at actual
  have hit : 0<μ (List.ofFn x) := by
    rw [actual]
    cases h with
    | zero => exact False.elim (NeZero.ne 0 rfl)
    | succ h =>
      simpa only [weight,List.ofFn_succ,marked.1,last,List.length_cons,List.length_ofFn] using live
  intro good
  have z := (freedom.mp good) _ marked hit _ (Arithmetic.repeat_symmetry u e)
  have ne := congrArg Fin.val z
  change d=0 at ne
  omega

theorem necessary [NeZero h] (cam : watches k μ w) (live : 0<w h h)
    (works : reads h μ) : late h k := by
  intro d a b c
  by_contra! e
  exact exposed cam live a b c e works

end EarlyWatch
