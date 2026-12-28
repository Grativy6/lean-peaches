import OuterBits
namespace Twenty

/- Only the two ordinary rows are proposed for each challenge.
   Recompute their counts, different low bytes and differing positions. -/
def six : List Edge := [
  (82,905),
  (18,867),
  (16,169),
  (196,788),
  (210,15),
  (18,978),
  (18,914)]
def sixteen : List Edge := [
  (426002,262158),
  (5266,116835),
  (37897,262185),
  (229394,116835),
  (487432,824329),
  (112647,487432),
  (41,524303),
  (262163,802827),
  (17,466954),
  (20,917545),
  (991242,524303),
  (18,37897),
  (378979,950284),
  (578566,262158),
  (112647,466954),
  (38034,41),
  (1021074,393229),
  (20,425996),
  (116835,786452),
  (365714,466954),
  (38034,524303),
  (524305,487432),
  (16,393257),
  (18,824466),
  (116835,262163),
  (116835,131113),
  (378979,578566),
  (578566,950284),
  (17,802827),
  (360466,425996),
  (18,262185),
  (16,524308),
  (262162,524303),
  (300041,425996),
  (261316,786452),
  (261316,131113),
  (472581,393229),
  (466954,802827),
  (641123,393229),
  (19,523460),
  (16,791698)]

set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem first_test : challenge 6 6 six=true := by decide +kernel
theorem last_test : challenge 16 5 sixteen=true := by decide +kernel

theorem low (d N b : Nat) (L : d≤6) (H : sufficient d N b) : 7≤b :=
  fails (by decide : 6≤6) first_test L H

theorem intermediate (d N b : Nat) (L : d≤16) (H : sufficient d N b) : 6≤b :=
  fails (by decide : 6≤16) last_test L H

end Twenty
