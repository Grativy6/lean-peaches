import AnyJump
open Window.Warning Window.Binary
#eval do
  for k in [1:25] do
    let start := 2*k+2
    let b := targetBits k start
    let r := periodRows k start b
    IO.println s!"{k} {b} {r.length} {pick (start+span k b) r}"
