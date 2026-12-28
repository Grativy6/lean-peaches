import FewerZeros

/- This client closes every displayed local premise at its actual value.
   It also keeps the warning semantic for the roster visible. -/
noncomputable section
namespace CheckedSeats
open FewerZeros Window.Warning

theorem credentials : inputs16 ∧ inputs18 ∧ inputs20 :=
  ⟨⟨Engine.early16,fun _ y pos _ lo _ _ _ _ offered => Engine.at16 y pos lo offered⟩,
    ⟨Engine.front18,Engine.at18⟩,⟨Engine.front20,Engine.at20⟩⟩

theorem three : Window.Slots.Between 16 17 ∧ Window.Slots.Between 18 19 ∧
    Window.Slots.Between 20 21 :=
  list_law credentials.1 credentials.2.1 credentials.2.2

theorem full_roster : combined 17 := together_law credentials.1

theorem strong_miss {x y : ℕ} (test : ShortRate.qualifies x) (no : ¬Extra x 16)
    (same : x%16=y%16) : Extra y 16 ↔ y=33 :=
  shut_law credentials.1 x y test no same

theorem five {x y : ℕ} (hx : Extra x 18) (hy : Extra y 18) (dx : x≠37) (dy : y≠37)
    (same : 143 &&& (x%256) = 143 &&& (y%256)) : x=y :=
  read_eighteen_law credentials.2.1 x y hx hy dx dy same

theorem six {x y : ℕ} (hx : Extra x 20) (hy : Extra y 20) (dx : x≠41) (dy : y≠41)
    (same : 175 &&& (x%256) = 175 &&& (y%256)) : x=y :=
  read_twenty_law credentials.2.2 x y hx hy dx dy same

end CheckedSeats
