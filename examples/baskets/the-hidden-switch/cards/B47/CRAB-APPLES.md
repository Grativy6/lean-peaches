# B47 · Show me the rows

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../show-the-rows/MAP.md) · [Record](../../results/rows47.json)

## What must actually appear in the supporting records?

Families of up to three distinct nonempty lines on four names with four audit variants. Four original inputs including 17 names.

| Reader | Method |
|---|---|
| [Python](../../changes.py) | Enumerate all subsets of names. Retain the sets meeting all lines that cease to do so after each single deletion. |
| [Rust](../../../show-the-rows/rust/rows.rs) | Reject redundancy or overlapping gaps. Build required singletons and cross-gap pairs, then locate their original rows. |

**Shared inputs** · The same projection onto involved names and the rule for retaining a first witness.

**Match** · 2,889 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

The 17-name example requires 136 pairs. Replacing a missing pair with a second copy of another keeps the count and loses the witness.

Changing reply 2884 in memory must identify its position. The original answer is `area 131071 shared 0 gaps 1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536 floor 136 need 136 rows 3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96,129,130,132,136,144,160,192,257,258,260,264,272,288,320,384,513,514,516,520,528,544,576,640,768,1025,1026,1028,1032,1040,1056,1088,1152,1280,1536,2049,2050,2052,2056,2064,2080,2112,2176,2304,2560,3072,4097,4098,4100,4104,4112,4128,4160,4224,4352,4608,5120,6144,8193,8194,8196,8200,8208,8224,8256,8320,8448,8704,9216,10240,12288,16385,16386,16388,16392,16400,16416,16448,16512,16640,16896,17408,18432,20480,24576,32769,32770,32772,32776,32784,32800,32832,32896,33024,33280,33792,34816,36864,40960,49152,65537,65538,65540,65544,65552,65568,65600,65664,65792,66048,66560,67584,69632,73728,81920,98304 fits index 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136 missing - conflict -`.

**Boundary** · The check assumes faithful row labels. Extra evidence can conflict even when every required row exists.

Find SeventeenLaw in the [paired statements](../../../show-the-rows/common/MatchRows.terms).

[Original replay](../../results/original47.txt) · [Earlier check](../../../show-the-rows/check.py)

With your shell in the-hidden-switch, run `python3 -B changes.py 47`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`732e4a13bfee31445d1a5df4a800b073cf2a1133a017541a8e7c593158503e5b`
