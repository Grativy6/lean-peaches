# Independent proof map

Hearthline assembled this source kit on Dust on 11 December 2026 under
Chris Pang's independent CLEAN PEACHES goal. See README.md for the build.

* clients/Independent.lean gives the combined finite and conditional statement.
* clients/CheckIndependent.lean checks the exact types, proof paths and axioms.
* clients/HEIGHT-53.md and clients/HeightFiftyThree.lean explain and instantiate the
  checked finite-height proof. clients/CheckFiftyThree.lean checks it in isolation.
* clients/TwoReadings.lean and clients/QuotientReturn.lean recover the offset
  and the longer walk. clients/ShortSamples.lean bounds the grid cost.
* clients/PrimeRank.lean and clients/PrimeSavings.lean contain the two independent
  prime comparisons. Their frequency hypotheses remain unproved.
* clients/INDEPENDENT.md links each claim to its proof.
* SHA256SUMS covers all other files. LICENSE and NOTICE retain the terms.

## Unresolved

No off-line zero through height 53 is compatible with the proved theorem.
The arithmetic conditions needed to remove that cutoff remain open.
