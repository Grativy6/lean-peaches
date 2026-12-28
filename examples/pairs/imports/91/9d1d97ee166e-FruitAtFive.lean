import FruitAt00
import FruitAt01
import FruitAt02
import FruitAt03
import FruitAt04
import FruitAt05
import FruitAt06
import FruitAt07
import FruitAt08
import FruitAt09
import FruitAt10
import FruitAt11
import FruitAt12
import FruitAt13
import FruitAt14
import FruitAt15
import FruitAt16
import FruitAt18
import FruitAt19
import FruitAt20
import FruitAt21
import FruitAt22
import FruitAt23
import FruitAt24
import FruitAt25
import FruitAt26
import FruitAt27
import FruitAt28
import FruitAt29
import FruitAt30
import FruitAt31
import FruitAt32
import FruitAt33
import FruitAt34
import FruitAt35
import FruitAt36
import FruitAt37
import FruitAt38
import FruitAt39
import FruitAt40
import FruitAt41
import FruitAt42
import FruitAt43
import LaneHidden

namespace FruitAt
open Stripes.Lanes
open Window.Roots

theorem full_five : Stripes.Slide.fullBlock (beginning 5) := by
  intro i hi
  interval_cases i
  · exact Stripes.Lanes.full row0
  · exact Stripes.Lanes.full row1
  · exact Stripes.Lanes.full row2
  · exact Stripes.Lanes.full row3
  · exact Stripes.Lanes.full row4
  · exact Stripes.Lanes.full row5
  · exact Stripes.Lanes.full row6
  · exact Stripes.Lanes.full row7
  · exact Stripes.Lanes.full row8
  · exact Stripes.Lanes.full row9
  · exact Stripes.Lanes.full row10
  · exact Stripes.Lanes.full row11
  · exact Stripes.Lanes.full row12
  · exact Stripes.Lanes.full row13
  · exact Stripes.Lanes.full row14
  · exact Stripes.Lanes.full row15
  · exact Stripes.Lanes.full row16
  · exact changed_count.2.2.2
  · exact Stripes.Lanes.full row18
  · exact Stripes.Lanes.full row19
  · exact Stripes.Lanes.full row20
  · exact Stripes.Lanes.full row21
  · exact Stripes.Lanes.full row22
  · exact Stripes.Lanes.full row23
  · exact Stripes.Lanes.full row24
  · exact Stripes.Lanes.full row25
  · exact Stripes.Lanes.full row26
  · exact Stripes.Lanes.full row27
  · exact Stripes.Lanes.full row28
  · exact Stripes.Lanes.full row29
  · exact Stripes.Lanes.full row30
  · exact Stripes.Lanes.full row31
  · exact Stripes.Lanes.full row32
  · exact Stripes.Lanes.full row33
  · exact Stripes.Lanes.full row34
  · exact Stripes.Lanes.full row35
  · exact Stripes.Lanes.full row36
  · exact Stripes.Lanes.full row37
  · exact Stripes.Lanes.full row38
  · exact Stripes.Lanes.full row39
  · exact Stripes.Lanes.full row40
  · exact Stripes.Lanes.full row41
  · exact Stripes.Lanes.full row42
  · exact Stripes.Lanes.full row43

end FruitAt
