import BinaryCut
import ForkFlow
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {k a d n b y h : ℕ} {tree : Tree}

def tally (k b : ℕ) : Tree → ℕ → ℕ → ℕ
  | .branch l r, a, d => tally k b l a (d+1)+tally k b r (a+2^d) (d+1)
  | .live _ h _ _, a, d => if h≤b then 2^(k.log2+h-d) else space (k.log2+b) d a
  | .fixed h _ _, a, d => if b≤h then space (k.log2+b) d a else 0

def liveStart : Tree → ℕ
  | .branch l r => max (liveStart l) (liveStart r)
  | .live _ h _ _ => h
  | .fixed .. => 0

def gone : Tree → ℕ
  | .branch l r => max (gone l) (gone r)
  | .live .. => 0
  | .fixed h _ _ => h+1

def start (t : Tree) : ℕ := max (liveStart t) (gone t)

def finalCount (k : ℕ) : Tree → ℕ → ℕ
  | .branch l r, d => finalCount k l (d+1) + finalCount k r (d+1)
  | .live _ h _ _, d => 2^(k.log2+h-d)
  | .fixed .., _ => 0

theorem start_split (l r : Tree) :
    start (.branch l r)=max (start l) (start r) := by
  rw [start,liveStart,gone,start,start];omega

theorem amount (V : Valid k tree a d) (lt : a<2^d)
    (low : 2^start tree ∣ y) (b : ℕ) :
    (slice k b y a d).card=tally k b tree a d := by
  induction tree generalizing a d with
  | branch l r il ir =>
    rw [start_split] at low
    rw [Valid] at V
    rw [partition k b y lt,tally]
    exact congrArg₂ (·+·)
      (il V.1 (by rw [pow_succ];omega)
        (dvd_trans (Nat.pow_dvd_pow _ (le_max_left _ _)) low))
      (ir V.2 (by rw [pow_succ];omega)
        (dvd_trans (Nat.pow_dvd_pow _ (le_max_right _ _)) low))
  | live i h e t =>
    rw [Valid] at V
    rw [start,liveStart,gone,max_eq_left (Nat.zero_le _)] at low
    exact V.2.mass V.1 low b
  | fixed h e t =>
    rw [Valid] at V
    rw [start,liveStart,gone,max_eq_right (Nat.zero_le _)] at low
    exact V.mass low b

theorem late_formula (tree : Tree) (le : start tree≤b) (d : ℕ) :
    tally k b tree a d=finalCount k tree d := by
  induction tree generalizing a d with
  | branch l r il ir =>
    rw [start_split,max_le_iff] at le
    rw [tally,finalCount,il le.1,ir le.2]
  | live i h e t =>
    rw [start,liveStart,gone] at le
    rw [tally,finalCount,ite_eq_left (by omega : h≤b)]
  | fixed h e t =>
    rw [start,liveStart,gone] at le
    rw [tally,finalCount,ite_eq_right (by omega : ¬b≤h)]

theorem table (V : Valid k tree 0 0) (low : 2^start tree ∣ y) (b : ℕ) :
    (states k b y).card=tally k b tree 0 0 := by
  rw [←root,amount V (by decide) low]

theorem last (V : Valid k tree 0 0) (low : 2^start tree ∣ y)
    (le : start tree≤b) :
    (states k b y).card=finalCount k tree 0 := by
  rw [table V low,late_formula tree le]

theorem first_stable (V : Valid k tree 0 0)
    (edge : tally k (start tree-1) tree 0 0 ≠ finalCount k tree 0) (b : ℕ) :
    (∀ u≥b, ∀ z : ℕ, 2^b ∣ z → (states k u z).card=finalCount k tree 0) ↔
      start tree ≤ b := by
  constructor
  · intro all
    by_contra! small
    exact edge (((table V (dvd_zero _) (start tree-1)).symm).trans
      (all (start tree-1) (by omega) 0 (dvd_zero _)))
  exact fun ge _ le _ low => last V (dvd_trans (Nat.pow_dvd_pow _ ge) low) (ge.trans le)

theorem cost_at (V : Valid k tree 0 0) (hk : 0<k) (b y bits : ℕ)
    (pos : 0<b) (low : 2^start tree ∣ y) :
    Cover.Given k b y bits ↔ tally k b tree 0 0≤2^bits := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Cover.given_iff _ _ _ _ hk,←table V low]
  have eq : states k (z+1) y=Cover.rows k (z+1) y := by
    rw [states,Cover.rows]
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  rw [eq]

end Window.Spill
