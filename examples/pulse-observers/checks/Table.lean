import Atlas

open Five Required Planner

def yn (b : Bool) := if b then "1" else "0"
def cutstr (b : Cuts) : String := String.join [yn b.ab,yn b.bc,yn b.cd,yn b.de]
def planstr : Plan → String
  | .out c => toString (Menus.index c)
  | .ask p a b =>
    let q := match p with
      | .ab => "a"
      | .bc => "b"
      | .cd => "c"
      | .de => "d"
    q ++ planstr a ++ planstr b

def main : IO Unit := do
  for w in Atlas.all do
    let bits := [A,B,C,D,E]
    let f := Atlas.read w
    let b := shape f
    let p := build b
    let input := String.join (bits.map fun c => yn (f c))
    let paths := String.intercalate "," (bits.map fun c => String.join ((path p c).map yn))
    let fees := String.intercalate "," (bits.map fun c => toString (bill p c))
    let answer := String.join (bits.map fun c => yn (f (label p c)))
    IO.println (String.intercalate "|" [input,cutstr b,cutstr (close b),yn (Atlas.fixed w),
      toString (rounds b),planstr p,paths,fees,answer])
