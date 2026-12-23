import PublicMeter
import PriceOfPair
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {i j k base w b p q r : ℕ}

theorem meter_pair (H : Meter k base w s)
    (hi : i∈s) (hj : j∈s) (ne : i≠j) (high : threshold s≤b+w+1)
    (eq : lengths s (b+w) i=common i j) (eq' : lengths s (b+w) j=common i j)
    (rest : ∀ a ∈ s.erase j, rent s a+radius (s.erase j) a≤b+w)
    (value : volume s base=p) (delta : 2^(rent s j-base)=q)
    (count : p=r+q) : (states k b 0).card=r := by
  have e := H.valid (y:=0) (dvd_zero _)
  have t := e.pair_price hi hj ne (top_room high) eq eq' rest H.floor
  rw [state_match H.factorial H.spacing]
  rw [delta,value,count] at t
  exact Nat.add_right_cancel t

end Window.Addresses
