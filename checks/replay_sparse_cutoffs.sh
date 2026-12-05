#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build CleanPeaches
out=.lake/build/lib/lean/clients
mkdir -p "$out"
for module in FirstPower PrefixRepair MovingPair IsolatedPrime PrimeTurn TurnSlack \
              WindowBand TurnGrid GridChecks GridCover PrefixRigidity PaidWindow \
              TailCancellation MertensEnvelope SparseCutoffs; do
  lake env lean -DwarningAsError=true -o "$out/$module.olean" "clients/$module.lean"
done
lake env lean -DwarningAsError=true clients/SparseCutoffsCheck.lean
