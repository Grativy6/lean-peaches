import Histories19

namespace Branch19
open Window.Nineteen Window.K
set_option exponentiation.threshold 2000

abbrev Path := Nat → Nat
def width (d : Nat) := 19^(d+2)
def test (d n : Nat) := ways n 16 ≡ 2^1031 [MOD width d]
def valid (d x : Nat) := x<width d ∧ test d x
def nextOK (d x : Nat) := ∃ y,valid (d+1) y ∧ y%width d=x
def several (d x : Nat) := x=west.row d ∨ x=east.row d
def child (d x i : Nat) := x+i*width d
def newest (d x : Nat) := x/width d
def badge (x : Nat) := x%361/19

theorem top (d : Nat) : 0<width d := by unfold width;positivity
theorem grow (d : Nat) : width (d+1)=19*width d := by
  unfold width
  rw [show d+1+2=d+2+1 by omega,pow_succ']
theorem bottom (d : Nat) : 361 ∣ width d := pow_dvd_pow 19 (by omega : 2≤d+2)

theorem next_test (d n : Nat) : test (d+1) n ↔ several d (n%width d) := by
  change matchesAt d n ↔ _
  rw [one_more]
  simp only [several,width,Nat.ModEq,Nat.mod_eq_of_lt (west.row_small _),
    Nat.mod_eq_of_lt (east.row_small _)]

variable {d x y i j : Nat} {f : Path}

theorem inside (H : several d x) : valid d x := by
  rcases H with rfl|rfl
  · exact ⟨west.row_small d,west.notebook.agrees d⟩
  · exact ⟨east.row_small d,east.notebook.agrees d⟩

theorem continues (d x : Nat) : nextOK d x ↔ several d x := by
  constructor
  · rintro ⟨y,⟨_,A⟩,rfl⟩
    exact (next_test d y).mp A
  · intro H
    have L := (inside H).1
    have E := Nat.mod_eq_of_lt L
    exact ⟨x,⟨by rw [grow];omega,(next_test d x).mpr (by rwa [E])⟩,E⟩

theorem join (X : x<width d) (I : i<19) :
    child d x i<width (d+1) ∧ child d x i%width d=x ∧ newest d (child d x i)=i := by
  unfold child newest
  have T := top d
  have A := Nat.mul_le_mul_right (width d) I
  rw [Nat.succ_mul] at A
  rw [grow,mul_comm i,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt X,
    Nat.add_mul_div_left _ _ T,Nat.div_eq_of_lt X]
  constructor
  · rw [mul_comm (width d) i];omega
  simp

theorem all_children (X : x<width d) (I : i<19) :
    valid (d+1) (child d x i) ↔ nextOK d x := by
  obtain ⟨T,U,_⟩ := join X I
  rw [valid,next_test,continues,U,and_iff_right T]

theorem choices (d y : Nat) : valid (d+1) y ↔
    ∃ x i,several d x ∧ i<19 ∧ child d x i=y := by
  constructor
  · rintro ⟨Y,H⟩
    rw [grow] at Y
    exact ⟨_,y/width d,(next_test _ _).mp H,(Nat.div_lt_iff_lt_mul (top d)).mpr Y,
      by rw [child,mul_comm (y/width d),Nat.mod_add_div]⟩
  · rintro ⟨x,i,H,I,rfl⟩
    exact (all_children (inside H).1 I).mpr ((continues _ _).mpr H)

theorem naming (X : several d x) (Y : several d y) (I : i<19) (J : j<19) :
    child d x i=child d y j ↔ x=y ∧ i=j := by
  constructor
  · intro E
    obtain ⟨_,U,V⟩ := join (inside X).1 I
    obtain ⟨_,W,Q⟩ := join (inside Y).1 J
    rw [E] at U V
    exact ⟨U.symm.trans W,V.symm.trans Q⟩
  · rintro ⟨rfl,rfl⟩;rfl

theorem key (d x i : Nat) : badge (child d x i)=badge x := by
  have M : 361∣i*width d := dvd_mul_of_dvd_right (bottom d) _
  unfold badge child
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd M,Nat.add_zero,Nat.mod_mod]

theorem aside (d : Nat) : badge (west.row d)=11 ∧ badge (east.row d)=15 := by
  rw [badge,badge,west.initial,east.initial];decide +kernel

theorem below (F : Notebook f) (I : i≤d) : f d%width i=f i := by
  induction I with
  | refl => exact Nat.mod_eq_of_lt (F.small _)
  | @step d H ih =>
    have E := (F.keeps d).of_dvd (pow_dvd_pow 19 (Nat.add_le_add_right H 2))
    exact Eq.trans E ih

theorem chosen (F : Notebook f) (d : Nat) :
    newest d (f (d+1))<19 ∧ child d (f d) (newest d (f (d+1)))=f (d+1) := by
  have V : f (d+1)<width (d+1) := F.small _
  rw [grow] at V
  refine ⟨(Nat.div_lt_iff_lt_mul (top d)).mpr V,?_⟩
  have E := Nat.mod_add_div (f (d+1)) (width d)
  rw [below F (Nat.le_succ d)] at E
  rw [child,newest,mul_comm (_/_)]
  exact E

theorem correct (F : Notebook f) (d : Nat) (I : i<19) :
    nextOK (d+1) (child d (f d) i) ↔ i=newest d (f (d+1)) := by
  rw [continues]
  have K (g : Path) (G : Notebook g) (H : child d (f d) i=g (d+1)) : f=g := by
    have A := (join (show f d<width d from F.small d) I).2.1
    rw [H,below G (Nat.le_succ d)] at A
    exact F.determined G (by rw [←F.first_entry d,←G.first_entry d,A])
  constructor
  · intro H
    have E : child d (f d) i=f (d+1) := by
      rcases H with W|W
      · exact W.trans (congrFun (K _ west.notebook W).symm _)
      · exact W.trans (congrFun (K _ east.notebook W).symm _)
    exact ((join (show f d<width d from F.small d) I).2.2.symm.trans (congrArg _ E))
  · intro E
    rw [E,(chosen F d).2]
    exact F.row_options _

def time (d : Nat) := ∃ g : Nat → Bool, ∀ y,valid (d+1) y →
  (g (newest d y)=true ↔ nextOK (d+1) y)
def twoTests (d : Nat) := ∃ g : Nat → Nat → Bool, ∀ y,valid (d+1) y →
  (g (badge y) (newest d y)=true ↔ nextOK (d+1) y)

theorem two_always (d : Nat) : twoTests d := by
  refine ⟨fun b i => decide (i=newest d (if b=11 then west.row (d+1) else east.row (d+1))),?_⟩
  intro y Y
  obtain ⟨x,t,H,I,rfl⟩ := (choices d y).mp Y
  have V := (join (inside H).1 I).2.2
  simp only [decide_eq_true_eq,key,V]
  rcases H with rfl|rfl
  · rw [(aside d).1,correct west.notebook _ I,ite_eq_left rfl]
  · rw [(aside d).2,correct east.notebook _ I,ite_eq_right (by decide : (15:Nat)≠11)]

theorem one_iff (d : Nat) :
    time d ↔ newest d (west.row (d+1))=newest d (east.row (d+1)) := by
  constructor
  · rintro ⟨g,G⟩
    have I := (chosen west.notebook d).1
    have P := G _ (inside (d:=d+1) (.inl rfl))
    have U := G _ ((choices d _).mpr ⟨_,_,.inr rfl,I,rfl⟩)
    rw [(join (show east.row d<width d from east.row_small d) I).2.2,correct east.notebook d I] at U
    exact U.mp (P.mpr ((continues _ _).mpr (.inl rfl)))
  · intro E
    refine ⟨fun j => decide (j=newest d (west.row (d+1))),?_⟩
    intro y Y
    obtain ⟨x,t,H,I,rfl⟩ := (choices d y).mp Y
    have V := (join (inside H).1 I).2.2
    simp only [decide_eq_true_eq,V]
    rcases H with rfl|rfl
    · exact (correct west.notebook d I).symm
    · rw [E,correct east.notebook d I]

def older (d : Nat) := ∃ g : Nat → Bool,∀ y,valid (d+1) y →
  (g (y%width d)=true ↔ nextOK (d+1) y)
def falseEnd (f : Path) (d x : Nat) := valid (d+1) x ∧ ¬nextOK (d+1) x ∧
  ∀ i,i≤d → x%width i=f i

theorem late (F : Notebook f) (d : Nat) : ∃ x,falseEnd f d x := by
  let t := if newest d (f (d+1))=0 then 1 else 0
  have I : t<19 := by unfold t;split <;> decide
  have A : f d<width d := F.small _
  refine ⟨child d (f d) t,(all_children A I).mpr ((continues _ _).mpr (F.row_options _)),?_,?_⟩
  · rw [correct F d I]
    unfold t;split <;> omega
  intro j J
  have M : width j∣width d := pow_dvd_pow 19 (by omega : j+2≤d+2)
  rw [←Nat.mod_mod_of_dvd _ M,(join A I).2.1,below F J]

theorem must_see (d : Nat) : ¬older d := by
  rintro ⟨g,G⟩
  obtain ⟨x,V,N,E⟩ := late west.notebook d
  have P := G _ (inside (d:=d+1) (.inl rfl))
  apply N
  rw [←G x V,E d le_rfl,←below west.notebook (Nat.le_succ d)]
  exact P.mpr ((continues _ _).mpr (.inl rfl))

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

/- Use short representatives. Evaluating the unreduced polynomial
   iteration would construct integers far larger than these witnesses. -/
theorem certify (d n : Nat) (L : n<width d)
    (C : (Window.Warning.along n 16).2%width (d+1)=2^1031%width (d+1)) :
    several d n := by
  rw [Window.Warning.along_exact] at C
  have T : test (d+1) n := C
  have G := (next_test d n).mp T
  rwa [Nat.mod_eq_of_lt L] at G

theorem label_w (d n : Nat) (S : several d n) (A : n%361=214) : west.row d=n := by
  rcases S with rfl|rfl
  · rfl
  · rw [east.initial] at A;exact False.elim ((by decide : ¬5+19*east.a=214) A)

theorem label_e (d n : Nat) (S : several d n) (A : n%361=290) : east.row d=n := by
  rcases S with rfl|rfl
  · rw [west.initial] at A;exact False.elim ((by decide : ¬5+19*west.a=290) A)
  · rfl

theorem digits :
    newest 0 (west.row 1)=14 ∧ newest 0 (east.row 1)=2 ∧
    newest 9 (west.row 10)=16 ∧ newest 9 (east.row 10)=16 := by
  rw [label_w 1 5268 (certify _ _ (by decide) (by decide +kernel)) (by decide),
      label_e 1 1012 (certify _ _ (by decide) (by decide +kernel)) (by decide),
      label_w 10 1899680380843646 (certify _ _ (by decide) (by decide +kernel)) (by decide),
      label_e 10 1878656668244058 (certify _ _ (by decide) (by decide +kernel)) (by decide)]
  decide +kernel

theorem base_case (x : Nat) : valid 0 x ↔ x<361 ∧ x%19=5 := by
  have C : ∀ i : Fin 361, (Window.Warning.along i.val 16).2%361=2^1031%361 ↔
      i.val%19=5 := by decide +kernel
  change x<361 ∧ ways x 16%361=2^1031%361 ↔ x<361 ∧ x%19=5
  apply and_congr_right
  intro H
  have U := C ⟨x,H⟩
  rw [Window.Warning.along_exact] at U
  exact U

end Branch19
