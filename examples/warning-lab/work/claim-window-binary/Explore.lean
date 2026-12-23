import Binomial

open Window.Binary Window.Warning

-- Executable evaluation of a proved finite list, separate from closing
-- a particular list equality by reduction in the kernel.
set_option maxRecDepth 8192
#eval do
  for m in [1:129] do
    let k := 2*m+1
    let b := (Odd.bound m).log2+1
    let kept := survivors k b
    let hits := kept.filter fun n => isPower n k
    IO.println s!"{k} {b} {kept.length} {hits}"
