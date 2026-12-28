# first/flat-price · Shared statement file

[All baskets](../BASKETS.md) · [How to read this table](../../../examples/pairs/README.md) · [Local statements](../../../examples/pairs/first/room-b/flat-price/common/FlatRoster.terms)

[#070 When the price stays the same](../070.md)

The last two columns count possible declarations and the extra fixed-width bits needed if the reader gets only the short name. These are properties of this edition’s table. A short name can occur in several kits. Read both definitions before inferring that the proofs agree in meaning.

[Record 1](../../../examples/pairs/first/room-b/flat-price/proofs.txt)

| Name | Lean | Rocq | Statement | Short name matches | Bits |
| --- | --- | --- | --- | ---: | ---: |
| FlatRoster.support_law | [L36](https://github.com/Grativy6/lean-peaches/blob/8ca95961c02a915283616931326168fbe30b1037/examples/pairs/first/room-b/flat-price/lean/FlatRoster.lean#L36) | [L260](https://github.com/Grativy6/lean-peaches/blob/8ca95961c02a915283616931326168fbe30b1037/examples/pairs/first/room-b/flat-price/rocq/FlatRoster.v#L260) | [SupportLaw](https://github.com/Grativy6/lean-peaches/blob/8ca95961c02a915283616931326168fbe30b1037/examples/pairs/first/room-b/flat-price/common/FlatRoster.terms#L1) | 4 | 2 |
| FlatRoster.stable_law | [L40](https://github.com/Grativy6/lean-peaches/blob/8ca95961c02a915283616931326168fbe30b1037/examples/pairs/first/room-b/flat-price/lean/FlatRoster.lean#L40) | [L396](https://github.com/Grativy6/lean-peaches/blob/8ca95961c02a915283616931326168fbe30b1037/examples/pairs/first/room-b/flat-price/rocq/FlatRoster.v#L396) | [StableLaw](https://github.com/Grativy6/lean-peaches/blob/8ca95961c02a915283616931326168fbe30b1037/examples/pairs/first/room-b/flat-price/common/FlatRoster.terms#L5) | 6 | 3 |
| FlatRoster.flat_law | [L44](https://github.com/Grativy6/lean-peaches/blob/8ca95961c02a915283616931326168fbe30b1037/examples/pairs/first/room-b/flat-price/lean/FlatRoster.lean#L44) | [L411](https://github.com/Grativy6/lean-peaches/blob/8ca95961c02a915283616931326168fbe30b1037/examples/pairs/first/room-b/flat-price/rocq/FlatRoster.v#L411) | [FlatLaw](https://github.com/Grativy6/lean-peaches/blob/8ca95961c02a915283616931326168fbe30b1037/examples/pairs/first/room-b/flat-price/common/FlatRoster.terms#L9) | 6 | 3 |
