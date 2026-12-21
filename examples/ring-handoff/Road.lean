import Origin
import SingleZero

/- Let D consist of offsets forward from a proposed boundary that
   are forbidden for the other marks. In particular offset one
   is forbidden, since the boundary must be followed by a hold. -/
namespace Road
open Finset
open scoped Pointwise Fin.NatCast
variable {h : ℕ} [NeZero h] {D A : Finset (Fin h)} {f : ℕ}

def trap (D A : Finset (Fin h)) :=
  ∀ x ∈ A, ∃ y ∈ A, y-x∈D

def escape (D : Finset (Fin h)) (f : ℕ) :=
  ∀ A : Finset (Fin h), A.card=f → ¬ trap D A

theorem preceding (p : A.Nonempty) (l : A.card<h) : ∃ j ∉ A, j+1 ∈ A := by
  apply Classical.byContradiction
  intro no
  have back : ∀ j ∈ A, j-1∈A := by
    intro j m
    by_contra ne
    exact no ⟨j-1,ne,by simpa⟩
  obtain ⟨r,e⟩ := p
  have loop : ∀ k : ℕ, r-(k:Fin h) ∈ A := by
    intro k
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [Nat.cast_succ,sub_add_eq_sub_sub]
      exact back _ ih
  have all : A=univ := by
    apply eq_univ_of_forall
    intro j
    have w := loop (r-j).val
    rw [Fin.natCast_eq_mk (r-j).isLt] at w
    simpa using w
  rw [all,card_univ,Fintype.card_fin] at l
  omega

theorem spread (one : 1∈D) (p : A.Nonempty) (bad : trap D A)
    (l : A.card≤f) (u : f≤h) : ∃ B : Finset (Fin h), B.card=f ∧ trap D B := by
  induction f,l using Nat.le_induction with
  | base => exact ⟨A,rfl,bad⟩
  | succ k _ ih =>
    obtain ⟨B,n,g⟩ := ih (by omega)
    have pos := card_pos.mpr p
    obtain ⟨i,e,m⟩ := preceding (A:=B) (card_pos.mp (by omega)) (by omega)
    refine ⟨insert i B,by rw [card_insert_of_notMem e,n],?_⟩
    intro x q
    rcases mem_insert.mp q with eq|a
    · subst x
      exact ⟨i+1,mem_insert_of_mem m,by simpa⟩
    obtain ⟨y,t,b⟩ := g x a
    exact ⟨y,mem_insert_of_mem t,b⟩

theorem short_trap (one : 1∈D) (l : f≤h) (g : escape D f)
    (p : A.Nonempty) (u : A.card≤f) : ¬trap D A := by
  intro bad
  obtain ⟨B,n,b⟩ := spread one p bad u l
  exact g B n b

def routes (D : Finset (Fin h)) : ℕ → Finset (Fin h)
  | 0 => {0}
  | n+1 => routes D n + insert 0 D

theorem base (D : Finset (Fin h)) (n : ℕ) : 0∈routes D n := by
  induction n with
  | zero => simp [routes]
  | succ n ih =>
    rw [routes]
    exact mem_add.mpr ⟨0,ih,0,mem_insert_self _ _,zero_add _⟩

/-- Keep the set of visited points on a path of at most n steps.
    It need not be a simple path. -/
theorem path {n : ℕ} {z : Fin h} (p : z∈routes D n) :
    ∃ V : Finset (Fin h), 0∈V ∧ z∈V ∧ V.card≤n+1 ∧
      ∀ i ∈ V, i≠z → ∃ j ∈ V, j-i∈D := by
  induction n generalizing z with
  | zero =>
    rw [routes,mem_singleton] at p
    subst z
    exact ⟨{0},by simp⟩
  | succ n ih =>
    rw [routes] at p
    obtain ⟨x,m,d,y,rfl⟩ := mem_add.mp p
    obtain ⟨S,o,w,c,q⟩ := ih m
    rcases mem_insert.mp y with e|g
    · subst d
      rw [add_zero]
      exact ⟨S,o,w,by omega,q⟩
    refine ⟨insert (x+d) S,mem_insert_of_mem o,mem_insert_self _ _,
      Nat.le_trans (card_insert_le _ _) (by omega),?_⟩
    intro t a v
    by_cases eq : t=x
    · subst t
      exact ⟨x+d,mem_insert_self _ _,by simpa⟩
    obtain ⟨j,u,p⟩ := q t ((mem_insert.mp a).resolve_left v) eq
    exact ⟨j,mem_insert_of_mem u,p⟩

theorem unique_zero (one : 1∈D) (l : f≤h) (g : escape D f) {n} (r : n<f) :
    SingleZero.unique (routes D n) (insert 0 D) := by
  intro x a d v e
  by_contra ne
  obtain ⟨S,o,w,z,b⟩ := path a
  apply short_trap one l g (A:=S) ⟨0,o⟩ (by omega)
  intro i p
  by_cases eq : i=x
  · subst i
    have diff : 0-x=d := by rw [← e,add_sub_cancel_left]
    exact ⟨0,o,by rw [diff];exact (mem_insert.mp v).resolve_left ne⟩
  exact b i p eq

theorem count (one : 1∈D) (zero : 0∉D) (l : f≤h) (g : escape D f) {n} (r : n≤f) :
    1+n*D.card ≤ (routes D n).card := by
  induction n with
  | zero => simp [routes]
  | succ n ih =>
    have t := ih (by omega)
    have q := SingleZero.lower (base D n) (mem_insert_self _ _)
      (unique_zero one l g (show n<f from r))
    rw [card_insert_of_notMem zero] at q
    rw [routes,Nat.succ_mul]
    omega

theorem limit (one : 1∈D) (zero : 0∉D) (l : f≤h) (g : escape D f) :
    1+f*D.card≤h := by
  have v := count one zero l g (Nat.le_refl f)
  have e := card_le_univ (routes D f)
  rw [Fintype.card_fin] at e
  exact v.trans e

end Road
