import PairLines
import AllDigits
noncomputable section
namespace FiveOrMore
open SevenExactly AllDigits
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
abbrev K := ℝ



def Ordered (m : Nat) (r : Nat → ℝ) :=
  ∀ i : Nat, i+1<m → r i<r (i+1)

def Forces (m : Nat) (q : Nat → Report) :=
  ∀ a b c d e f : ℝ, OneEllipse.Nonzero a b c d e f →
    (∀ i : Nat, i<m → Hits (q i) a b c d e f) → OneEllipse.Proper a b c d e f

def Design (m n : Nat) :=
  ∃ r : Nat → ℝ, ∃ q : Nat → Report, Ordered m r ∧
     (∀ i, i<m → Correct n (r i) (q i)) ∧ Forces m q

theorem ordered_law (r : Nat → ℝ) (m : Nat) (p : Ordered m r) (i j : Nat)
    (h : i<j) (g : j<m) : r i<r j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i=j
    · subst i;exact p _ g
    exact lt_trans (ih (by omega) (by omega)) (p _ g)

def center (p : Report) : Guard.XY ℝ := ((2*p.1:ℝ),(2*p.2:ℝ))

theorem center_law (p : Report) : Coordinates p (center p) := by
  simp only [Coordinates,Guard.inside,Guard.inBand,Guard.unitBox,Guard.iv,Guard.lo,Guard.hi,
    Guard.subI,Guard.addI,Guard.unitI,Guard.x,Guard.y,Guard.zx,Guard.zy,center]
  push_cast
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

open PairLines

theorem hit_law (l r : Line) (p : Report) (h : quadratic l r p=0) :
    Hits p (qA l r) (qB l r) (qC l r) (qD l r) (qE l r) (qF l r) := by
  refine ⟨center p,center_law p,?_⟩
  have v : (quadratic l r p:ℝ)=0 := by rw [h];simp
  unfold quadratic x y at v
  push_cast at v
  simp only [OneEllipse.through,OneEllipse.value,Guard.evalQ,Guard.x,Guard.y,center]
  exact v

theorem bad_law (l r : Line) (live : Live l r) (d : test l r = 0) :
    OneEllipse.Nonzero (qA l r:ℝ) (qB l r) (qC l r) (qD l r) (qE l r) (qF l r) ∧
    ¬OneEllipse.Proper (qA l r:ℝ) (qB l r) (qC l r) (qD l r) (qE l r) (qF l r) := by
  constructor
  · rintro ⟨a,b,c,_⟩
    have a0 : qA l r = 0 := by exact_mod_cast a
    have b0 : qB l r = 0 := by exact_mod_cast b
    have c0 : qC l r = 0 := by exact_mod_cast c
    exact live.elim (fun u => u a0) (fun v => v.elim (fun u => u b0) (fun u => u c0))
  · intro h
    apply h.2
    have v : (test l r:ℝ)=0 := by rw [d];simp
    unfold test at v
    push_cast at v
    unfold OneEllipse.full OneEllipse.sized OneEllipse.delta Guard.detQ Guard.deltaQ
    linarith

theorem four_law (m : Nat) (q : Nat → Report) (small : m≤4) : ¬Forces m q := by
  obtain ⟨l,r,v,z,a,b,c,d⟩ := PairLines.four_law (q 0) (q 1) (q 2) (q 3)
  obtain ⟨live,dead⟩ := bad_law l r v z
  intro h
  apply dead
  apply h _ _ _ _ _ _ live
  intro i u
  apply hit_law
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> assumption

theorem necessary_law (m n : Nat) (p : Design m n) : 5≤m ∧ 7≤n := by
  obtain ⟨r,q,_,cal,f⟩ := p
  constructor
  · by_contra h
    exact four_law m q (by omega) f
  · by_contra h
    have low : n≤6 := by omega
    obtain ⟨a,b⟩ := counterpart_law n
    exact b (f _ _ _ _ _ _ a (fun i hi => rivals_law n low _ _ (cal i hi)))

def seed {V : Type} (p q r s t : V) : Nat → V
  | 0 => p
  | 1 => q
  | 2 => r
  | 3 => s
  | _ => t

theorem seed_law (n : Nat) (h : 7≤n) : Design 5 n := by
  obtain ⟨a,b,c,d,e,p,q,r,s,t,g1,g2,g3,g4,h1,h2,h3,h4,h5,f⟩ := (five_law n).mpr h
  refine ⟨seed a b c d e,seed p q r s t,?_,?_,?_⟩
  · intro i hi
    have u : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases u with rfl|rfl|rfl|rfl <;> simp [seed] <;> assumption
  · intro i hi
    have u : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases u with rfl|rfl|rfl|rfl|rfl <;> simp only [seed] <;> assumption
  · intro a b c d e g nz ok
    exact f _ _ _ _ _ _ nz (ok 0 (by decide)) (ok 1 (by decide)) (ok 2 (by decide))
      (ok 3 (by decide)) (ok 4 (by decide))

def insertOne {V : Type} (s : Nat → V) (v : V) : Nat → V
  | 0 => s 0
  | 1 => v
  | i+2 => s (i+1)

theorem extend_law (m n : Nat) (h : Design m n) : Design (m+1) n := by
  have enough := (necessary_law _ _ h).1
  obtain ⟨r,q,ord,correct,ok⟩ := h
  let mid := (r 0+r 1)/2
  have left := (correct 0 (by omega)).1
  have right := (correct 1 (by omega)).2.1
  have gap : r 0 < r 1 := ord 0 (by omega)
  obtain ⟨v,good⟩ := sample_law n mid (by unfold mid;linarith) (by unfold mid;linarith)
  refine ⟨insertOne r mid,insertOne q v,?_,?_,?_⟩
  · intro i hi
    match i with
    | 0 => change r 0 < mid;unfold mid;linarith
    | 1 => change mid < r 1;unfold mid;linarith
    | j+2 => exact ord (j+1) (by omega)
  · intro i hi
    match i with
    | 0 => exact correct 0 (by omega)
    | 1 => exact good
    | j+2 => exact correct (j+1) (by omega)
  · intro a b c d e f nz hits
    apply ok _ _ _ _ _ _ nz
    intro i hi
    match i with
    | 0 => exact hits 0 (by omega)
    | j+1 => exact hits (j+2) (by omega)

theorem exact_law (m n : Nat) : Design m n ↔ 5≤m ∧ 7≤n := by
  refine ⟨necessary_law m n,?_⟩
  rintro ⟨a,b⟩
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases v : m+1=5
    · rw [v];exact seed_law _ b
    exact extend_law _ _ (ih (by omega))

theorem actual_law (n : Nat) (r : K) (q : Report) (ok : Correct n r q) :
    Hits q 290 (-1623) (-245) (SevenExactly.S n*(-198825))
      (SevenExactly.S n*274110) (SevenExactly.S n*SevenExactly.S n*(-131857839)) := by
  obtain ⟨lo,hi,a1,b1,c1,d1⟩ := ok
  let s := SevenExactly.S n
  refine ⟨(s*EverySquare.posX r,s*EverySquare.posY r),?_,?_⟩
  · simp only [Coordinates,Guard.inside,Guard.inBand,Guard.unitBox,Guard.iv,Guard.lo,Guard.hi,
      Guard.subI,Guard.addI,Guard.unitI,Guard.x,Guard.y,Guard.zx,Guard.zy,s,SevenExactly.S]
    push_cast
    exact ⟨⟨a1,b1⟩,c1,d1⟩
  · have h := EverySquare.parent_law r lo hi
    norm_num [ArcBox.eval,Strips.original,Strips.conic,Strips.aa,Strips.bb,Strips.cc,
      Strips.dd,Strips.ee,Strips.ff,ArcBox.embed] at h
    have z := congrArg (fun u : K => s*s*u) h
    simp only [OneEllipse.through,OneEllipse.value,Guard.evalQ,Guard.x,Guard.y]
    unfold s at *
    linarith only [z]

theorem thirteen_law (n : Nat) : Design 13 n ↔ 7≤n := by rw [exact_law];omega
theorem seventeen_law (n : Nat) : Design 17 n ↔ 7≤n := by rw [exact_law];omega
end FiveOrMore
