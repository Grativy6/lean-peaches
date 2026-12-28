import Trade20
namespace Twenty
open Window.Address
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem outcome (d x y : Nat) (D : 6≤d) (X : pass d x) (Y : pass d y) :
    x%256=y%256 ↔ x%2^target d=y%2^target d := by
  constructor
  · intro K
    have G := digit_address (i:=7) resolves20 (n:=x) (r:=y) K
    have H : Decides 10 27 d 7 (target d) 0 :=
      (stairs20 D _ _ _).mpr (by simp [cap20,target])
    exact H _ _ (Nat.zero_le _) (Nat.zero_le _) X Y G
  exact fun K => clip K (le_max_left 8 (d-1))

def lasts (d N a : Nat) := ∃ n,N≤n ∧ pass d n ∧ n%256=a

theorem places : (rows 1).all (fun x => decide (x%256 ∈ addresses))=true := by
  decide +kernel

theorem exactly (d N a : Nat) (H : 7≤d) : lasts d N a ↔ a ∈ addresses := by
  refine ⟨?_,fun A => recurring A d N⟩
  rintro ⟨x,_,X,rfl⟩
  have V := List.all_eq_true.mp places _ (hits 1 (reduce H X))
  have E : x%2^reach (rung 1)%256=x%256 :=
    Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2^reach (rung 1))
  rw [E] at V
  exact of_decide_eq_true V

theorem roster : addresses.Nodup ∧ addresses.length=20 := by decide

end Twenty
