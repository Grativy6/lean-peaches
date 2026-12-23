import BandPlan

/- The generator is only a source of a proposed square root. Both
   the square and the proposed digit positions are checked directly. -/
namespace Stripes.Binary

def squareForm (x : ℕ) := 16368508691*x*x+45045

def stepRoot : ℕ → ℕ
  | 0 => 1
  | d+1 => let r := stepRoot d
           (r*(3+737319473986095*r*r)/2) % (2^(2^(d+1)+2))

def control := 45045*stepRoot 23
def precisionBits := 8388608
def lastWidth := 12000000

def route : List (ℕ × ℕ) :=
  [(114,56), (164,106), (214,156), (272,205),
   (359,263), (489,350), (676,477), (960,666),
   (1381,949), (2012,1370), (2955,2001), (4363,2942),
   (6475,4350), (9640,6462), (14386,9626), (21500,14371),
   (32168,21483), (48169,32153), (72166,48153), (108158,72148),
   (162143,108140), (243117,162123), (364578,243099), (546763,364558),
   (820040,546743), (1229952,820020), (1844819,1229931), (2767116,1844798),
   (4150558,2767093), (6225718,4150535), (9338454,6225695), (12000000,8000967)]

def disjointWidths : List ℕ :=
  [64, 116, 168, 219, 282, 375, 512, 715,
   1019, 1472, 2146, 3156, 4667, 6932, 10326, 15416,
   23047, 34489, 51650, 77388, 115994, 173899, 260755, 391036,
   586452, 879575, 1319256, 1978776, 2968052, 4451961, 6677823, 10016613]

theorem checked_square : squareForm control % 2^precisionBits = 0 := by decide +kernel

theorem checked_plan : plan control precisionBits lastWidth 64 route = true := by
  decide +kernel

end Stripes.Binary
