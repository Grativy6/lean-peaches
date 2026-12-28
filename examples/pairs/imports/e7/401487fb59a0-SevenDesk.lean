import Mathlib.Tactic.Ring

/- The negative entries in a row are deliberate. Absorb the signs of
   AB-AC-AD-BC-BD+CD+P into the seven numbers. Work after clearing a
   common positive denominator. The received numbers may be signed. -/
namespace SevenDesk

inductive Site where
  | ab | ac | ad | bc | bd | cd | p
  deriving DecidableEq, Repr

open Site
abbrev Row := Site → ℤ
def vec (a b c d e f g : ℤ) : Row
  | ab => a | ac => b | ad => c | bc => d | bd => e | cd => f | p => g
def packet (a b c d e f g : ℤ) : Row := vec a (-b) (-c) (-d) (-e) f g
def total (x : Row) := x ab + x ac + x ad + x bc + x bd + x cd + x p
def mark (a b c d : ℤ) : Row := vec (a*b) (-(a*c)) (-(a*d)) (-(b*c)) (-(b*d)) (c*d) 0
def protocol (b : Bool) : Row := if b then mark 1 7 (-3) (-5) else mark 1 2 (-4) 1
def read (g x : Row) := -total (fun i => g i * x i)
def bump (x : Row) (i : Site) (d : ℤ) : Row := fun j => x j + if j=i then d else 0
def away (x y : Row) (i : Site) := ∀ j, j≠i → x j=y j
def geometry (x y : Row) := away x y p
def possible (x : Row) (q : ℤ) (b : Bool) (y : Row) :=
  total y=0 ∧ (x=y ∨ (q=read (protocol b) y ∧ ∃ i, away x y i))
def apart (g : Row) := ∀ i j, g i=g j → i=j

variable {x y z : Row} {q : ℤ} {b c : Bool} {i : Site}

theorem add_one (x : Row) (i : Site) (d : ℤ) :
    total (bump x i d)=total x+d := by
  cases i <;> simp [bump,total] <;> omega

theorem price (g x : Row) (i : Site) (d : ℤ) :
    read g (bump x i d)=read g x - d*g i := by
  cases i <;> simp [read,total,bump] <;> ring

theorem fixed (h : away x y i) : y=bump x i (y i-x i) := by
  funext j
  by_cases e : j=i
  · subst j
    simp [bump]
  · simp [bump,e,h j e]

theorem restore (ok : possible x q b y) :
    ∃ i, y=bump x i (-total x) ∧ (total x≠0 → q=read (protocol b) y) := by
  obtain ⟨bal,h|⟨a,i,e⟩⟩ := ok
  · subst y
    exact ⟨p,by funext j; simp [bump,bal],fun ne => (ne bal).elim⟩
  · have h := fixed e
    have val := congrArg total h
    rw [add_one] at val
    exact ⟨i,h.trans (by rw [show y i-x i = -total x by omega]),fun _ => a⟩

theorem match_check {g : Row} (uniq : apart g) (a : possible x q b y)
    (h : possible x q c z) (e : total x≠0 → read g y=read g z) : y=z := by
  obtain ⟨i,yi,_⟩ := restore a
  obtain ⟨j,zj,_⟩ := restore h
  rw [yi,zj]
  by_cases zero : total x=0
  · funext k
    simp [bump,zero]
  · have eq := e zero
    rw [yi,zj,price,price] at eq
    have equal : (-total x)*g i=(-total x)*g j := by omega
    rw [uniq i j (mul_left_cancel₀ (neg_ne_zero.mpr zero) equal)]

theorem designs (b : Bool) : apart (protocol b) := by
  intro i j
  cases b <;> cases i <;> cases j <;> decide

theorem unique (a : possible x q b y) (h : possible x q b z) : y=z := by
  obtain ⟨_,_,left⟩ := restore a
  obtain ⟨_,_,right⟩ := restore h
  exact match_check (designs b) a h fun ne => (left ne).symm.trans (right ne)

theorem agreement (a : total y=0) (h : total z=0) (e : geometry y z) : y=z := by
  have eq := fixed e
  have ht := congrArg total eq
  rw [add_one,a,h] at ht
  symm
  exact eq.trans (by funext j; simp [bump,show z p-y p=0 by omega])

end SevenDesk
