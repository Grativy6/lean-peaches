import CleanPeaches.Seed
import CleanPeaches.Replay

run_cmd do
  CleanPeaches.Replay.checkCase `Int.gcd_eq_gcd_ab
    CleanPeaches.Seed.bezout (← `(term| CleanPeaches.Seed.bezout))
