import First
import Mathlib.Data.Finset.Card

/- What does the receiving observer have? At a marked terminal
   word the start of the last run is h. The change count is the
   number of true flags. A side label may inspect the complete word. -/
namespace Origin
open RingJob Selection Finset
open scoped Fin.NatCast

variable {h : ℕ} [NeZero h]

def changes (x : Word h) := (univ.filter (fun i => x i=true)).card

def report (x : Word h) := (h,changes x)

def tagged (h m : ℕ) [NeZero h] :=
  ∃ send : Word h → Fin m, ∃ read : ℕ × ℕ → Fin m → Fin h,
    correct (fun w => read (report w) (send w))

def clocks (h : ℕ) [NeZero h] :=
  ∃ read : ℕ × ℕ → Fin h, correct (fun w => read (report w))

/-- Put the sole hold at any nonterminal address. -/
def gap (i : Fin (h-1)) : Fin h := ⟨i.val+1,by omega⟩

def missing (i : Fin (h-1)) : Word h := fun j => decide (j≠gap i)

theorem mixed (i : Fin (h-1)) : marked (missing i) := by
  have ne : (0 : Fin h) ≠ gap i := by
    intro e
    have z := congrArg Fin.val e
    simp [gap] at z
  exact ⟨by simp [missing,ne],gap i,by simp [missing]⟩

omit [NeZero h] in
theorem identical (i : Fin (h-1)) : report (missing i)=(h,h-1) := by
  have e : (univ.filter (fun j => missing i j=true))=univ.erase (gap i) := by
    ext x
    simp [missing]
  rw [report,changes,e,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem fixed {i : Fin (h-1)} {u} (a : edge (missing i) u) : u+1 = gap i := by
  simpa [missing] using a.2

theorem lower {m} (p : tagged h m) : h-1 ≤ m := by
  obtain ⟨send,read,ok⟩ := p
  let f := fun i : Fin (h-1) => send (missing i)
  have inj : Function.Injective f := by
    intro i j e
    have a := fixed (ok.1 _ (mixed i))
    have b := fixed (ok.1 _ (mixed j))
    change send (missing i)=send (missing j) at e
    dsimp only at a b
    rw [identical,e] at a
    rw [identical] at b
    have g := congrArg Fin.val (a.symm.trans b)
    simpa [gap,Fin.ext_iff] using g
  simpa using Fintype.card_le_of_injective f inj

theorem restricted {w : Word h} (p : marked w) {i} (e : edge w i) :
    i.val<h-1 := by
  have ne : i+1≠(0 : Fin h) := by
    intro eq
    have y := e.2
    rw [eq,p.1] at y
    contradiction
  by_contra! g
  have t : i.val.succ=h := by omega
  apply ne
  rw [← show (i.val : Fin h) = i by rw [Fin.natCast_eq_mk i.isLt],← Nat.cast_succ,t]
  apply Fin.ext
  rw [Fin.val_natCast,Nat.mod_self,Fin.val_zero]

theorem upper {m} (l : 2≤h) (s : ∃ F : Word h → Fin h, correct F) (bound : h-1≤m) :
    tagged h m := by
  obtain ⟨F,f⟩ := s
  let send := fun w : Word h =>
    if p : (F w).val < m then (⟨(F w).val,p⟩ : Fin m) else ⟨0,by omega⟩
  let read := fun (_ : ℕ × ℕ) (x : Fin m) => (x.val : Fin h)
  have g : ∀ w, marked w → read (report w) (send w) = F w := by
    intro w p
    have v := restricted p (f.1 w p)
    unfold send read
    rw [dite_eq_left (by omega),Fin.natCast_eq_mk (F w).isLt]
  refine ⟨send,read,?_,?_⟩
  · intro w p
    dsimp only
    rw [g w p]
    exact f.1 w p
  intro w p t r
  dsimp only
  rw [g _ (moved p r),g w p]
  exact f.2 _ p _ r

theorem only_clocks (l : 3≤h) : ¬ clocks h := by
  rintro ⟨read,q⟩
  have u : tagged h 1 := ⟨fun _ => 0,fun p _ => read p,q⟩
  have := lower u
  omega

theorem price (m : ℕ) : tagged 19 m ↔ 18≤m :=
  ⟨lower,upper (by decide) ⟨pick,First.reader19⟩⟩

theorem five (b : ℕ) : tagged 19 (2^b) ↔ 5≤b := by
  rw [price]
  constructor
  · intro p
    apply Nat.le_of_not_gt
    intro f
    have e := Nat.pow_le_pow_right (n:=2) (by decide) (show b≤4 by omega)
    omega
  exact fun p => Nat.le_trans (show 18≤2^5 by decide) (Nat.pow_le_pow_right (by decide) p)

end Origin
