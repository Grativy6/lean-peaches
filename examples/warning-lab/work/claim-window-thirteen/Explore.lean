import OddRows

/- This is a run of the executable, separate from kernel proofs.
   Each row reports the allowance, bound, candidate count and solutions. -/
open Window.Warning.Odd
#eval do
  for m in [1:21] do
    let l := parts m
    IO.println s!"{2*m+1} {bound m} {(rows m l).length} {winners m}"
