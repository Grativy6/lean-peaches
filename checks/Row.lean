import CleanPeaches.Seed
import CleanPeaches.Replay

run_cmd do
  CleanPeaches.Replay.checkCase `CleanPeaches.Seed.rowCertificate
    CleanPeaches.Seed.row (← `(term| CleanPeaches.Seed.row))
