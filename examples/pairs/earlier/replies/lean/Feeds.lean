import Inventory
namespace Swings
open OneMore.Swap

def gross (c : Nat) (r : Row) := r.map (fun x => x+(c:Int))
def book (c : Nat) (r : Row) : Feed := fun t => ((gross c r).take t).sum
def value (c : Nat) (r : Row) := net c (book c r)
def sound (c : Nat) (r : Row) := ∀ x∈r, -(c:Int)≤x
def row (x r m s z : Int) (tail : Row) := 1::x::(-r)::m::(-s)::z::tail
def turned (x r m s z : Int) (tail : Row) := 1::(-r)::x::m::z::(-s)::tail

variable {c t : Nat} {x r m s z : Int} {tail : Row}

theorem zero (c : Nat) (ns : Row) : value c ns 0=0 := by simp [value,net,book]
theorem next (c : Nat) (x : Int) (ns : Row) (t : Nat) :
    value c (x::ns) (t+1)=x+value c ns t := by
  simp only [value,net,book,gross,List.map_cons,List.take_succ_cons,List.sum_cons,
    Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
  omega

theorem genuine {ns : Row} (h : sound c ns) : Valid (book c ns) := by
  refine ⟨rfl,?_⟩
  induction ns with
  | nil => intro t;simp [book,gross]
  | cons x ns ih =>
    have left := h x (by simp)
    have good : sound c ns := fun y ymem => h y (by simp [ymem])
    intro t;cases t with
    | zero => simp [book,gross];omega
    | succ i =>
      change x+c+book c ns i≤x+c+book c ns (i+1)
      exact Int.add_le_add_left (ih good i) _

theorem later (c : Nat) (ns : Row) (t : Nat) : value c ns t≤(ns.take t).sum := by
  induction ns generalizing t with
  | nil =>
    have p := Int.mul_nonneg (show 0≤(c:Int) by omega) (show 0≤(t:Int) by omega)
    simp [value,net,book,gross];omega
  | cons x ns ih =>
    cases t with
    | zero => simp [zero]
    | succ t =>
      rw [next,List.take_succ_cons,List.sum_cons]
      exact Int.add_le_add_left (ih t) _

theorem twoEdits (c : Nat) (x r m s z : Int) (tail : Row) (t : Nat) :
    edit (book c (row x r m s z tail)) 1 4 t=book c (turned x r m s z tail) t := by
  unfold row turned edit
  cases t with
  | zero => rfl
  | succ t =>
    cases t with
    | zero => rfl
    | succ t =>
      cases t with
      | zero => simp [swap,gain,book,gross];omega
      | succ t =>
        cases t with
        | zero => simp [swap,book,gross];omega
        | succ t =>
          cases t with
          | zero => simp [swap,book,gross];omega
          | succ t =>
            cases t with
            | zero => simp [swap,gain,book,gross];omega
            | succ t =>
              rw [unchanged (by omega),unchanged (by omega)]
              simp only [book,gross,List.map_cons,List.take_succ_cons,List.sum_cons]
              omega

theorem validBoth (h : sound c (row x r m s z tail)) :
    Valid (book c (row x r m s z tail)) ∧ Valid (edit (book c (row x r m s z tail)) 1 4) :=
  ⟨genuine h,valid_swap (valid_swap (genuine h) 1) 4⟩

theorem editsStock (x r m s z : Int) (tail : Row) :
    (turned x r m s z tail).Perm (row x r m s z tail) := by
  unfold turned row
  apply List.Perm.cons
  exact (List.Perm.swap _ _ _).trans
    (.cons _ (.cons _ (.cons _ (List.Perm.swap _ _ _))))
end Swings
