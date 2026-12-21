import Selection

/- Carry-over check. The two-pulse carry is 1/q - q - 137.
   Both the endpoint data and the compatible reset are comparison
   inputs from the earlier experiment, not outputs of the clocks. -/
namespace RemainderCheck

def scale : Nat := 10000000000000
def lower : Nat := 72973525632
def upper : Nat := 72973525654

/-- The carry decreases on positive q. Cross-multiply at both ends.
    The first ratio is obtained at the high endpoint, the second
    at the low one. The one-unit width here is a grid step. -/
def inBand (m d : Nat) :=
  0<d ∧
  d*(scale*scale-upper*upper-137*upper*scale) ≤ m*(upper*scale) ∧
  m*(lower*scale) ≤ d*(scale*scale-lower*lower-137*lower*scale)

theorem between (m d : Nat) (h : inBand m d) :
    1881*d < 65536*m ∧ 65536*m < 1882*d := by
  unfold inBand scale lower upper at h
  omega

theorem no_event (m : Nat) : ¬inBand m 65536 := by
  intro h
  have p := between m _ h
  omega

theorem minimal (m d : Nat) (h : inBand m d) : 8327 ≤ d := by
  unfold inBand scale lower upper at h
  have upperCut : 1533*m < 44*d := by omega
  have lowerCut : 195*d < 6794*m := by omega
  omega

theorem compatible : inBand 239 8327 ∧ 2*570519=137*8327+239 := by
  unfold inBand scale lower upper
  decide

/-- The lower grid neighbor can itself be made from two points.
    This selection also took place after comparing to the reference. -/
def floorCells : List Readings.Point := [(14,7),(12,4)]

theorem gap (a : Fin 2) :
    Readings.mass a 16 floorCells=1881 ∧
    239*65536 = 8327 * Readings.mass a 16 floorCells +
      Pascal.tally 16 (fun w => if Arrival.since a w=Events.changes a w then 1 else 0) := by
  rw [Selection.verified a (xs:=floorCells) (by decide) (by decide),Readings.agree]
  decide

end RemainderCheck
