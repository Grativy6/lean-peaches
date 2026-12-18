import Erasure
import Lean.Data.Json

/- Public outcomes for a synthetic teaching exercise. The fixture also
contains a private-view simulator. It is never a channel for real consent. -/
open Chair Chair.Loss Lean

def showReceipt (p : Receipt) : Json :=
  let status := match p.status with
    | .ready => "ready"
    | .hold => "hold"
    | .unknown => "unknown"
  Json.mkObj [("scope",toJson p.scope),("revision",toJson p.rev),
              ("status",toJson status),("lost",toJson p.loss)]

def cases (n : Nat) (i : Fin n) : Json :=
  let g := start 17 0 i
  let lifted := revise 17 0 i true
  let stayed := revise 17 0 i false
  let again := update lifted (self lifted i false)
  let missNo := erase i stayed.choices
  let missYes := erase i lifted.choices
  let path := [true,true,true]
  let send := fun p => showReceipt (relay p path)
  let staleYes := update again (self g i true)
  let wrongScope := update g {self g i true with scope := 18}
  let anonymous := update g {self g i true with principal := none}
  let visibleHold := showReceipt (publishView g)
  let perActor := fun (a : Fin n) =>
    Json.mkObj [
      ("selfYes",send (publishView (update g (self g a true)))),
      ("claimsOther",send (publishView (update g {self g i true with principal := some a}))),
      ("fromReadyToNo",send (publishView (update lifted (self lifted a false)))),
      ("dropAnotherRow",send (report g.scope g.rev (erase a g.choices)))]
  Json.mkObj [
    ("initial",visibleHold),
    ("afterRelays",send (publishView g)),
    ("reaffirmed",send (publishView stayed)),
    ("lifted",send (publishView lifted)),
    ("withdrawn",send (publishView again)),
    ("replay",send (publishView staleYes)),
    ("oldReceipt",showReceipt (receive again.scope again.rev (some (publishView lifted)))),
    ("otherScope",send (publishView wrongScope)),
    ("unauthenticated",send (publishView anonymous)),
    ("missingNo",send (report 17 1 missNo)),
    ("missingYes",send (report 17 1 missYes)),
    ("silentYes",send (invent 17 1 missNo true)),
    ("silentNo",send (invent 17 1 missYes false)),
    ("lostPacket",showReceipt (relay (publishView stayed) [true,false,true])),
    ("renewed",send (publishView (update stayed (self stayed i true)))),
    ("byActor",toJson ((List.finRange n).map perActor))]

def main : IO Unit :=
  IO.println (toJson ((List.finRange 17).map (cases 17))).compress
