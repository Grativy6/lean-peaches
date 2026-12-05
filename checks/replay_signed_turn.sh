#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build CleanPeaches
out=.lake/build/lib/lean/clients
mkdir -p "$out"
for module in FirstPower PrefixRepair MovingPair ResiduePrice PeriodicTail ResiduePairMoment \
              TurnPrice SignedTail SignedWorksheet IsolatedPrime PrimeTurn TurnSlack \
              WindowBand TurnGrid GridChecks GridCover TurnLimits EveryCutoff \
              PrefixRigidity MinimumWindow GrowthBarrier AnchorTransfer; do
  lake env lean -DwarningAsError=true -o "$out/$module.olean" "clients/$module.lean"
done
lake env lean -DwarningAsError=true clients/TurnCheck.lean
lake env lean -DwarningAsError=true clients/WindowCheck.lean
