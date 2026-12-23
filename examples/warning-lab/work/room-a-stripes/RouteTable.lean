import RouteData

/- Eight surviving labels. Each checked record gives the shape and
   divisibility budget, the recurrence coefficients, a separating
   residue for large m, and the finite checks at 28 through 79. -/
namespace Stripes.Group3

def r8_0 : Route :=
  ⟨0, 8, 2, 1, 8, 4, 0, 16, 30,
    3, 105, 73343, 702916, 262333696,
    -8028, 5001506048, 2109157787988214192,
    1, 5379195649, 24008930108, 7701015,
    188636234, 144818921, 541738012, 20354663224491579450285⟩

set_option maxHeartbeats 1600000 in
theorem r8_0_ok : r8_0.Valid := by
  constructor
  · constructor <;> decide +kernel
  · unfold Route.expansion
    decide +kernel
  · constructor <;> decide +kernel
  constructor
  · decide +kernel
  · decide +kernel
  · unfold Route.shortCheck
    decide +kernel

def r8_1 : Route :=
  ⟨1, 8, 2, 9, 8, 4, 0, 16, 27,
    3, 15, 72057, 93124, 209719992,
    -1044, 601920112, 10553703561967083920,
    3, 1730737083, 1188145396, 360285,
    9734084, 46855225, 67588788, 37142034343019269045333⟩

set_option maxHeartbeats 1600000 in
theorem r8_1_ok : r8_1.Valid := by
  constructor
  · constructor <;> decide +kernel
  · unfold Route.expansion
    decide +kernel
  · constructor <;> decide +kernel
  constructor
  · decide +kernel
  · decide +kernel
  · unfold Route.shortCheck
    decide +kernel

def r9_0 : Route :=
  ⟨0, 9, 1, 1, 9, 4, 3, 19, 25,
    1, 315, 886965, 4389324, 6809140574,
    -4329, 22255666026, 27435077824393744480,
    225, 3496475161, 7770211026, 1241751,
    15219282, 26392529, 30422679, 1287332478548890068425⟩

set_option maxHeartbeats 1600000 in
theorem r9_0_ok : r9_0.Valid := by
  constructor
  · constructor <;> decide +kernel
  · unfold Route.expansion
    decide +kernel
  · constructor <;> decide +kernel
  constructor
  · decide +kernel
  · decide +kernel
  · unfold Route.shortCheck
    decide +kernel

def r9_1 : Route :=
  ⟨1, 9, 2, 5, 8, 4, 0, 17, 30,
    1, 315, 898725, 2076636, 2928879872,
    -8028, 4881751296, 26043597594868305584,
    45, 17949036125, 20971722876, 6291075,
    168244964, 793169313, 555903692, 7939155023128330975825⟩

set_option maxHeartbeats 1600000 in
theorem r9_1_ok : r9_1.Valid := by
  constructor
  · constructor <;> decide +kernel
  · unfold Route.expansion
    decide +kernel
  · constructor <;> decide +kernel
  constructor
  · decide +kernel
  · decide +kernel
  · unfold Route.shortCheck
    decide +kernel

def r11_1 : Route :=
  ⟨1, 11, 1, 3, 9, 7, 0, 21, 31,
    27, 105, 771487, 1505076, 5896578854,
    -41481, 216854595906, 1080891377725488877680,
    1, 595192191169, 542005788342, 81006135,
    1067141698, 265081609, 1202528823, 32082936864675616384893⟩

set_option maxHeartbeats 1600000 in
theorem r11_1_ok : r11_1.Valid := by
  constructor
  · constructor <;> decide +kernel
  · unfold Route.expansion
    decide +kernel
  · constructor <;> decide +kernel
  constructor
  · decide +kernel
  · decide +kernel
  · unfold Route.shortCheck
    decide +kernel

def r13_0 : Route :=
  ⟨0, 13, 1, 1, 13, 8, 2, 26, 36,
    9, 51975, 2359670985, 12929056950, 349942570846832,
    -7870635, 11249658462190320, 130747274304846984466057836,
    33075, 168346096975083, 372488448331474, 3708054405,
    45477841643, 9118540465, 59697644949, 19174512358931524338489⟩

set_option maxHeartbeats 1600000 in
theorem r13_0_ok : r13_0.Valid := by
  constructor
  · constructor <;> decide +kernel
  · unfold Route.expansion
    decide +kernel
  · constructor <;> decide +kernel
  constructor
  · decide +kernel
  · decide +kernel
  · unfold Route.shortCheck
    decide +kernel

def r15_0 : Route :=
  ⟨0, 15, 1, 1, 15, 10, 1, 29, 52,
    9, 4729725, 859283929035, 4890710163990, 543200446402735892,
    -766747485, 18046823862386903580, 750931344358435519452594312516,
    33075, 22324077723290307363, 49382310328724304026, 122877601852005,
    1507095297900382, 1368055473901353, 2803254163867957, 12158400097014666292301⟩

set_option maxHeartbeats 1600000 in
theorem r15_0_ok : r15_0.Valid := by
  constructor
  · constructor <;> decide +kernel
  · unfold Route.expansion
    decide +kernel
  · constructor <;> decide +kernel
  constructor
  · decide +kernel
  · decide +kernel
  · unfold Route.shortCheck
    decide +kernel

def r15_1 : Route :=
  ⟨1, 15, 1, 1, 11, 10, 0, 28, 42,
    9, 675675, 6968876805, 42853888470, 257575886344136,
    -106060455, 9609979089036600, 28027916967855018759306876,
    22275, 2180257864119731, 5593979005928882, 211389263085,
    2733289743542, 3121178295585, 3243356029437, 35966602281388321193489⟩

set_option maxHeartbeats 1600000 in
theorem r15_1_ok : r15_1.Valid := by
  constructor
  · constructor <;> decide +kernel
  · unfold Route.expansion
    decide +kernel
  · constructor <;> decide +kernel
  constructor
  · decide +kernel
  · decide +kernel
  · unfold Route.shortCheck
    decide +kernel

end Stripes.Group3
