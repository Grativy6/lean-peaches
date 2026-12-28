import Feedback
namespace Twenty
open Window.Address

def padded (d N W n : Nat) :=
  ∃ x,N≤x ∧ pass d x ∧ x%256=n%256 ∧ seen 10 27 W x=seen 10 27 (extent d) n

theorem padding (d N W n : Nat) (D : 6≤d) (U : extent d≤W) (P : pass d n) :
    padded d N W n := by
  have K : seen 10 27 (extent d) n < 2^extent d := below _ _
  have V := Nat.pow_le_pow_right (by decide : 0<2) U
  obtain ⟨z,Z,H,G,S⟩ := continuation (q:=4) (r:=n) (d:=d) resolves20
    (by decide : 2*10<2*2^4) (by unfold extent;omega) U P
    (Nat.lt_of_lt_of_le K V) (Nat.mod_eq_of_lt K) N
  exact ⟨z,Z,H,clip G (show 8≤1+extent d by unfold extent;omega),S⟩

def initial := addresses ++ [82,137,169,210]
def startRows := [517,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,41,99,146,196,82,137,169,210]
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

theorem all_initial : (rows 0).all (fun x => decide (x%256∈initial))=true := by decide +kernel
theorem starts_six :
    startRows.map (·%256)=initial ∧ startRows.all (allowed 6)=true := by decide +kernel

theorem exactly6 (N a : Nat) : lasts 6 N a ↔ a∈initial := by
  constructor
  · rintro ⟨x,_,X,rfl⟩
    have H := List.all_eq_true.mp all_initial _ (hits 0 X)
    have E : x%2^reach (rung 0)%256=x%256 :=
      Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^reach (rung 0))
    rw [E] at H
    exact of_decide_eq_true H
  intro A
  rw [←starts_six.1] at A
  obtain ⟨x,I,rfl⟩ := List.mem_map.mp A
  have P := (checked 6 x).mp (List.all_eq_true.mp starts_six.2 x I)
  obtain ⟨y,Y,E,H⟩ := arbitrarily_large (l:=8) (by decide : 20<2*2^4) P N
  exact ⟨y,Y,H,E⟩

theorem roster6 : initial.Nodup ∧ initial.length=24 := by decide
end Twenty
