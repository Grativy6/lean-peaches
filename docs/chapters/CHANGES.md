# Move one piece

Start at a reading of four. Red is seven, blue is ten, and the rule is twice red minus blue. Let blue grow by one. More gets taken away, so the reading falls to three. If a second person sees just those two readings and knows blue was the only length that moved, they can recover its sign. A move of +1 produced a change of −1. The signed coefficient on blue was −1.

Run these commands from the checkout. The first asks the reader to **make** the change to the original worksheet. The second asks what the two observations alone reveal.

    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --change examples/requests/signed-row.json coordinate 2 11
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --work row.slope 4 1 3

## The mathematical rule

For a finite row with coefficients $r_j$, replace the coordinate $v_i$ by $w$. Subtract the old reading from the new one. Every unchanged term cancels, leaving $r_i(w-v_i)$. Changing the coefficient instead gives $(r'_i-r_i)v_i$. These identities also hold in a ring where multiplication depends on order.

For an **integer row**, a known displacement $d$ and observed change $b$ are compatible with an integer coefficient exactly when $d$ divides $b$. A nonzero displacement gives the one possible coefficient $b/d$. If the coordinate stayed put and the reading changed, the fixed-row explanation fails. If both stayed put, every integer coefficient fits that observation. For example, the old proposal to go from 3 to 6 after a coordinate moves by −6 would need coefficient −1/2. This rules it out using the change alone.

The receipt result allows the old reading and the displacement to vary with the information already visible to a receiver. Within any one group of indistinguishable observations, a nonzero displacement distinguishes exactly the different slopes. At a zero displacement the slopes can all share a label for the new reading. This proves which distinctions a receipt must carry for that question. [General proof](../../CleanPeaches/Translation/SignedEdit.lean) · [Small checks](../../checks/SignedChange.lean)

## A receiver can change the ticket

The same command works on four other kinds of measurement. Column numbers start at one. A supplied mass belongs to the old board.

| Ticket | Edits |
| --- | --- |
| Signed row | `coordinate COLUMN VALUE`, `coefficient COLUMN VALUE` |
| Shifted fibre | `shift D`, `old-address A`, `new-address A`, `measure OLD MASS`, `remeasure OLD MASS`, `unmeasure OLD` |
| Scaled integral | `dimension N`, `factor D`, `at-most B`, `exact B` |
| Ideal allowance | `index N`, `coordinates K` |
| Hidden coefficient | `old-reading X`, `displacement D`, `new-reading Y` |

For the tag at old hook 6, changing the shift from −2 to +1 puts the same five units at new hook 7. Withdrawing the old measurement leaves the address known and the weight open.

    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --change examples/requests/moved-tag.json shift 1
    cargo run --quiet --locked --manifest-path reader/Cargo.toml -- --change examples/requests/moved-tag.json unmeasure 6

A receiver can add a previously missing measurement, including a measured zero. To replace an existing different measurement, say `remeasure`. For a chart, an exact new amount is an additional premise when the previous worksheet supplied only a ceiling.

## Hand it to the next person

`--json --change REQUEST FIELD VALUES` returns both readings, the original request, the applied operation, its witness and the formula’s source record. The SHA-256 of the exact file or input bytes identifies the earlier request. The implementation digest covers the release that performed the edit. The formula may have an earlier checkpoint of its own. Read the short `reading` for the bench explanation or take `after.request` as the next receiver’s executable ticket. Both `--consult -` and `--change -` read a UTF-8 ticket from standard input.

When the original request carries additional assumptions, private notes or an issuer’s terms, the changed ticket keeps them under `derivation.earlier_context`, labelled with the earlier request digest. Each new modification names its parent and its own edit. Keep the before/after reports alongside the latest request to replay the entire history. Permission to use or share the revised work depends on the participants’ own terms. Both the mathematics and the reader run with an empty stamp list. [Comparing two Book declarations](../../interop/README.md) · [Finite receipts and vocabulary exchange](TRANSLATION.md)
