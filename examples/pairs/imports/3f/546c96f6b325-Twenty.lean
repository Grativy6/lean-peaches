import Stair20
import DeepPairs

namespace Twenty
open Window.Address Window.Warning Window.Samples
set_option maxRecDepth 16000
set_option maxHeartbeats 6400000

/- Each certificate retains its low byte while allowing arbitrarily
   deep count tests and arbitrarily large starting cutoffs. -/
def seeds : List (Nat × Nat) := [
  (13829,0),(54278,0),(47111,0),(28680,0),(5129,3),(8202,1),(16395,1),(12,1),
  (13,0),(14,0),(15,0),(16,0),(17,1),(18,5),(19,2),(20,2),
  (41,3),(2147,2),(1170,5),(15556,2)]

def root (i : Fin 20) := (seeds[i.val]?.getD (0,0)).1
def extra (i : Fin 20) := (seeds[i.val]?.getD (0,0)).2
def addr (i : Fin 20) := root i%256
def addresses : List Nat := [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,41,99,146,196]

theorem starts (i : Fin 20) : Regular 20 4 5 (extra i) (root i) := by
  rw [regular_iff]
  exact (by decide +kernel : ∀ j : Fin 20, 2^(5+extra j) ∣ (along (root j) 20).2 ∧
    ((along (root j+stride 4 5) 20).2-(along (root j) 20).2)%2^(5+extra j+1)=2^(5+extra j)) i

theorem instances (i : Fin 20) (d N : Nat) :
    ∃ x,N≤x ∧ pass d x ∧ x%256=addr i := by
  have H : ∀ z : Fin 20,extra z≤5 := by decide +kernel
  obtain ⟨x,X,U,P⟩ := any_precision (by decide : 20<2*2^4) (H i) (starts i) d N
  exact ⟨x,X,P,clip U (by decide : 8≤4+5)⟩

theorem recurring {r} (A : r∈addresses) (d N : Nat) : ∃ x,N≤x ∧ pass d x ∧ x%256=r := by
  have H : addresses.all (fun a => decide (∃ i : Fin 20,addr i=a))=true := by decide +kernel
  have E := List.all_eq_true.mp H r A
  obtain ⟨i,rfl⟩ := of_decide_eq_true E
  exact instances i d N

theorem enough (d N b : Nat) (S : sufficient d N b) : 5≤b := by
  obtain ⟨l,L,G⟩ := S
  choose y H using fun i => instances i d N
  let report : Fin 20 → Fin l.length → Bool := fun i j => bit (y i) (l.get j)
  have I : Function.Injective report := by
    intro i j E
    have K : equal l (y i) (y j) := by
      intro x X
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp X
      exact congrFun E k
    have F := G _ _ (H i).1 (H j).1 (H i).2.1 (H j).2.1 K
    have P : y i%256=y j%256 := clip F (le_max_left 8 (d-1))
    rw [(H i).2.2,(H j).2.2] at P
    exact (by decide +kernel : ∀ a c : Fin 20, addr a=addr c → a=c) i j P
  have T := Fintype.card_le_of_injective report I
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool] at T
  by_contra! U
  have Z := Nat.pow_le_pow_right (by decide : 0<2) (show l.length≤4 by omega)
  omega

def price (d : Nat) := if d<7 then 7 else if d<17 then 6 else 5

theorem exact_cost (d N b : Nat) (H : 6≤d) :
    sufficient d N b ↔ price d≤b := by
  unfold price
  by_cases E : d<7
  · rw [ite_eq_left E]
    exact ⟨low _ _ _ (by omega),fun B => ⟨first,B,all_seven _ _ H⟩⟩
  rw [ite_eq_right E]
  by_cases M : d<17
  · rw [ite_eq_left M]
    exact ⟨intermediate _ _ _ (by omega),fun B => ⟨middle,B,all_six _ _ (by omega)⟩⟩
  rw [ite_eq_right M]
  exact ⟨enough _ _ _,fun B => ⟨five,B,all_five _ _ (by omega)⟩⟩

end Twenty
