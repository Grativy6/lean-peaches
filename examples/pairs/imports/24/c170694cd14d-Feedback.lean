import ActualRows

namespace Twenty.Adaptive
open Window.Address

abbrev Agenda := List Panel
def q5 : Agenda := [[5],[3,1],[0,6,3,0],[2,1,0,4,0,4,6,2],[1,4,0,0,2,2,0,1,0,0,0,6,0,0,0,6]]
def wait : Agenda := [[1],[3],[4],[5],[2,2,2,6,2,2,2,6,2,6,2,6,2,6,2,6]]
def q6 : Agenda := [[0],[1],[2],[4,4,4,4,3,3,3,3],[5],[6]]

def index (a : Panel) (k : Nat) := a[k]?.getD (a.headD 0)
def run : Agenda → Nat → (Nat → Bool) → List Bool
  | [],_,_ => []
  | a::u,k,x =>
    let b := x (index a k)
    b::run u (2*k+if b then 1 else 0) x

def steps (t : Agenda) (n : Nat) := run t 0 (bit n)
def directs (d N : Nat) (send : Nat → List Bool) :=
  ∀ x y,N≤x → N≤y → pass d x → pass d y →
    send x=send y → x%2^target d=y%2^target d
def restricted (t : Agenda) := t.all (fun a => a.all (fun i => decide (i<7)))
def view (t : Agenda) (n : Nat) := run t 0 (short 7 n).testBit
def verify (t : Agenda) (u : Nat) := restricted t &&
  valid ((rows u).map (fun n => (view t n,n%256)))

theorem size (t : Agenda) (k : Nat) (x) : (run t k x).length=t.length := by
  induction t generalizing k with
  | nil => rfl
  | cons a t ih => simp only [run,List.length_cons,ih]

theorem small {a : Panel} (k : Nat) (H : a.all (fun i => decide (i<7))=true) :
    index a k<7 := by
  simp only [List.all_eq_true,decide_eq_true_eq] at H
  unfold index
  by_cases K : k<a.length
  · rw [List.getElem?_eq_getElem K]
    exact H _ (List.getElem_mem K)
  rw [List.getElem?_eq_none (by omega)]
  cases a with
  | nil => decide
  | cons i _ => exact H _ (by simp : i∈_)

theorem follows {t : Agenda} {x y : Nat} (R : restricted t=true)
    (H : seen 10 27 7 x=seen 10 27 7 y) (k : Nat) :
    run t k (bit x)=run t k (short 7 y).testBit := by
  induction t generalizing k with
  | nil => rfl
  | cons a t ih =>
    rw [restricted,List.all_cons,Bool.and_eq_true] at R
    have E : bit x (index a k) = (short 7 y).testBit (index a k) := by
      rw [digit x (small k R.1),H,actual]
    simp only [run,E,ih R.2]

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem checked : verify q5 0=true ∧ verify wait 1=true ∧ verify q6 0=true := by decide +kernel

theorem usable {t : Agenda} {u} (V : verify t u=true) (d N : Nat) (D : rung u≤d) :
    directs d N (steps t) := by
  rw [verify,Bool.and_eq_true] at V
  have A (x : Nat) (X : pass d x) :
      (steps t x,x%256) ∈ (rows u).map (fun n => (view t n,n%256)) := by
    let n := x%2^reach (rung u)
    have E : n%2^reach (rung u)=x%2^reach (rung u) := Nat.mod_mod _ _
    have U : n%256=x%256 := clip E (show 8≤reach (rung u) by unfold rung reach;omega)
    have B := digit_address resolves20 (i:=7) (n:=n) (r:=x) U
    exact List.mem_map.mpr ⟨n,hits u (reduce D X),Prod.ext (follows V.1 B.symm 0).symm U⟩
  intro x y _ _ X Y E
  have Z := List.all_eq_true.mp (List.all_eq_true.mp V.2 _ (A x X)) _ (A y Y)
  exact (outcome d x y (by unfold rung at D;omega) X Y).mp (by simpa [E] using Z)

theorem directed (d N : Nat) (D : 6≤d) : directs d N (steps q5) := usable checked.1 d N D
theorem one_reply (d N : Nat) (D : 7≤d) : directs d N (steps wait) := usable checked.2.1 d N D
theorem two_round (d N : Nat) (D : 6≤d) : directs d N (steps q6) := usable checked.2.2 d N D

def feedback (d N b : Nat) :=
  ∃ t : Agenda,t.length≤b ∧ directs d N (steps t)

theorem floor {d N : Nat} {t : Agenda} (G : directs d N (steps t)) : 5≤t.length := by
  choose y H using fun i => instances i d N
  let send : Fin 20 → Fin t.length → Bool :=
    fun i j => (steps t (y i)).get ⟨j.val,by rw [steps,size];exact j.isLt⟩
  have I : Function.Injective send := by
    intro i j E
    have K : steps t (y i) = steps t (y j) := by
      apply List.ext_getElem
      · rw [steps,steps,size,size]
      intro a A B
      exact congrFun E ⟨a,by rwa [steps,size] at A⟩
    have F := G _ _ (H i).1 (H j).1 (H i).2.1 (H j).2.1 K
    have P : y i%256=y j%256 := clip F (le_max_left 8 (d-1))
    rw [(H i).2.2,(H j).2.2] at P
    exact (by decide +kernel : ∀ a c : Fin 20, addr a=addr c → a=c) i j P
  have T := Fintype.card_le_of_injective send I
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool] at T
  by_contra! U
  have Z := Nat.pow_le_pow_right (by decide : 0<2) (show t.length≤4 by omega)
  omega

theorem optimum (d N b : Nat) (D : 6≤d) : feedback d N b ↔ 5≤b := by
  constructor
  · exact fun ⟨_,L,G⟩ => le_trans (floor G) L
  · exact fun B => ⟨q5,B,directed d N D⟩

end Twenty.Adaptive
