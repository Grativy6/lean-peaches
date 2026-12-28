import LampDesk
namespace Lamps

/- Any one designated early lamp may be numbered first. Only the choice
   of the last question has to ignore the other early answers. -/
def routed (p : Plan) := ∀ b x y, p.pick (b::x) = p.pick (b::y)
def wire (n k : Nat) := ∃ p, valid n (k+1) 2 p ∧ routed p
variable {n k a l : Nat} {p : Plan} {c : Nat → Word}

theorem different (C : Chain k a l c) {i j : Nat} (I : i<j) (J : j<l) (b : Bool) :
    b::c i ≠ b::c j := by
  intro E
  have h := (C.size i (by omega)).2
  rw [(List.cons.inj E).2,(C.size j J).2] at h
  omega

theorem line (G : safe n p) (D : routed p) (C : Chain k a l c) (b : Bool) :
    run l (fun i => ind (rows n p) (b::c i)) ≤ 2 := by
  apply separate (paint:=fun i =>
    if p.ask (p.pick (b::c 0)) (atRow n p (b::c i)) then 1 else 0)
  · intros; apply small
  · intros; split <;> decide
  intro i j I J X Y
  obtain ⟨N,T⟩ := bridge G (found.mp X) (found.mp Y)
    (extend (fun h => h) (C.nest i j (by omega) J)) (different C I J b)
  rw [D b (c 0) (c j),N,T]
  decide

theorem fork (G : safe n p) (D : routed p) (C : Chain k a 2 c) :
    run 2 (fun i => ind (rows n p) (false::c i) + ind (rows n p) (true::c i)) ≤ 3 := by
  simp only [run,Nat.zero_add]
  have A := small (rows n p) (true::c 1)
  have B := small (rows n p) (false::c 1)
  have F := small (rows n p) (true::c 0)
  have K := small (rows n p) (false::c 0)
  apply Decidable.byContradiction
  intro H
  have X : true::c 1 ∈ rows n p := found.mp (by omega)
  have Y : true::c 0 ∈ rows n p := found.mp (by omega)
  have Z : false::c 0 ∈ rows n p := found.mp (by omega)
  have N := (bridge G Z Y (extend (by simp) (fun _ h => h)) (by simp)).1
  have T := (bridge G Y X (extend (by simp) (C.nest 0 1 (by decide) (by decide)))
    (different C (i:=0) (j:=1) (by decide) (by decide) true)).2
  rw [D true (c 1) (c 0)] at T
  exact Bool.noConfusion (N.symm.trans T)

theorem packed (P : 0<l) (C : Chain k a l c) :
    min 4 (l+1) ≤ run l (fun i => light (k+1) 1 (false::c i) + light (k+1) 1 (true::c i)) := by
  rw [run_add]
  have E := C.center
  have F : min 2 (1+(l-2)) ≤ run l (fun i => light (k+1) 1 (false::c i)) := by
    apply segment (b:=low (k+1) 1-a)
    · unfold low; omega
    intro i I J
    unfold low at I J
    apply Nat.le_of_eq
    symm
    apply active
    unfold layer low
    rw [wt,(C.size i (by omega)).2]
    omega
  have T : min 2 l ≤ run l (fun i => light (k+1) 1 (true::c i)) := by
    apply segment (b:=low (k+1) 1-a-1)
    · unfold low; omega
    intro i I J
    unfold low at I J
    apply Nat.le_of_eq
    symm
    apply active
    unfold layer low
    rw [wt,(C.size i (by omega)).2]
    omega
  omega

theorem bound (V : valid n (k+1) 2 p) (D : routed p) : n ≤ seats (k+1) 1 := by
  have G := necessary V.2.2
  have L : ∀ x ∈ rows n p, List.length x = k+1 := by
    intro x M
    rw [←(get M).2]
    exact V.1 _ (get M).1
  rw [←count n p,←number (unique_rows G) L,seats,mass,mass]
  apply compare_cube
  intro a l c C
  by_cases z : l=0
  · subst l; exact Nat.le_refl _
  apply Nat.le_trans _ (packed (by omega) C)
  by_cases t : l=2
  · subst l; exact fork G D C
  rw [run_add]
  have A := line G D C false
  have B := line G D C true
  by_cases u : l=1
  · subst l
    simp only [run]
    have F := small (rows n p) (true::c 0)
    have K := small (rows n p) (false::c 0)
    omega
  omega

theorem nothing_saved (n k : Nat) : wire n k ↔ allows n (k+1) 1 := by
  rw [capacity _ _ _ (by decide)]
  constructor
  · exact fun ⟨_,V,D⟩ => bound V D
  · intro H
    obtain ⟨L,B,C⟩ := build (q:=1) (by decide) H
    refine ⟨survey (k+1) 1,⟨L,fun x => Nat.lt_trans (B x) (by decide),C⟩,?_⟩
    intro b x y
    have U := B (b::x)
    have V := B (b::y)
    omega

end Lamps
