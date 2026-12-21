import Actual

/- The impossibility on even rings survives arbitrary reallocations
   of weight inside clock cells. A two-change witness has a prefix
   that the clocks alone identify. -/
noncomputable section
namespace TwiceAround
open RingJob Selection Alias Actual Pattern Flow Hidden
variable {n h : ℕ} [NeZero h] {w : Rates} {μ : Tree}

omit [NeZero h] in
theorem pair_weight (s : Shows μ w) (law : Law w)
    (x : Word (n+1)) (p : x 0=true) (q : Origin.changes x=2) :
    μ (List.ofFn x) = w (n+1) (n+1) := by
  have two := (Actual.count x).trans q
  rw [List.ofFn_succ,p,GapWord.changes] at two
  let u := List.ofFn fun i : Fin n => x i.succ
  have ca : GapWord.changes u=1 := Nat.succ.inj two
  have r := GapWord.count_le u
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (show GapWord.last u≠0 by omega)
  have c : ways (GapWord.last u) (GapWord.changes u)=1 := by simp [ca,e,ways]
  rw [List.ofFn_succ,p,unique_children s law u c true,GapWord.weight,
    GapWord.last,List.length_cons,List.length_ofFn]

theorem present_two (s : Shows μ w) (law : Law w) (x : Word h)
    (p : x 0=true) (q : Origin.changes x=2) : μ (List.ofFn x)=w h h := by
  cases h with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ t => exact pair_weight s law x p q

theorem even_obstacle (s : Shows μ w) (law : Law w)
    (last : 0<w h h) (enough : 4≤h) (even : h%2=0) :
    ¬reads h μ := by
  let d := h/2
  have len : h=2*d := by unfold d;omega
  have l : 1<d := by omega
  let x := RepeatWord.word h d 1
  have p : marked x := RepeatWord.valid len (by decide) (by decide) l
  have c : Origin.changes x=2 := RepeatWord.size len l
  have live : 0<μ (List.ofFn x) := by rwa [present_two s law _ p.1 c]
  intro ok
  have unique := (free_iff x).mp ((freedom.mp ok) x p live)
  have m : 2≤(sym x).card := RepeatWord.copies len (by omega) 1
  omega

theorem eighteen (s : Shows μ w) (law : Law w) (last : 0<w 18 18) :
    ¬ reads 18 μ := even_obstacle s law last (by decide) (by decide)

theorem nineteen (μ : Tree) : reads 19 μ :=
  freedom.mpr (fun _ m _ => obstruction First.reader19 m)

end TwiceAround
