# Exactly four missing roots

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Try an ending](inspect.html) · [Original question](RETURN.md) · [Formal count](FourExact.lean) · [Records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md).

The allowance is \(K=1\,082\,027\,908\,414\,798\). The cleared polynomial is \(F_K(X)=K!\sum_{i=0}^{K}\binom Xi\). Its number of **distinct** roots in the binary integers is exactly

\[
 \boxed{1\,082\,027\,908\,414\,794}.
\]

The previous proof already put a ceiling of \(K-4\) on that count. The new proof supplies the same number of distinct occupied addresses. We can also answer a query about **any** low binary word at the width returned by [the lookup](AtK.lean).

## What to try

- Start at **64**. In the region 0 modulo 64 we need 50 bits. Exactly one root ends in 64 at that width.
- Try **99**. Its region uses 55 bits. That address has no root.
- Try **0**, then **562,949,953,421,312** (2⁴⁹). Their low 49 bits are identical. At 50 bits the first address is empty and the second contains one root. [Lean control](../../receipt-archives/2026-12-22-room-a-stripes/SharpExample.lean).
- Try **32**, then **Reserved word**. Both select 32 modulo 64. The first word is empty. The second, 1,681,428,156,776,480 modulo \(2^{51}\), is occupied by the root inherited from the short polynomial.
- For a precision check try **72,057,594,037,928,034** and the next integer. They differ by one and would round to the same JavaScript floating-point number. The reader keeps each digit. The first has a root at the tested width and the second is empty.

The width is part of each statement. One root in a region can select just one of its next two digits. No result on the page asserts that the number typed is itself a root or a hit.

## How 148 regions can cover a quadrillion indices

The interpolation identity from [the earlier argument](RETURN.md) uses indices 0 through K. Write \(P_c\) for the interpolation polynomial stopped at index c, keeping the weights \(w_i=(-2)^i\binom Ki\) fixed. Let \(B_c=\prod_{i=0}^c(X-i)\). The recurrence is

\[
 P_{c+1}=(X-c-1)P_c+w_{c+1}B_c.
\]

A region fixes \(X\equiv a\pmod{2^d}\). Its certificate chooses a cutoff c, a common coefficient order v and a final depth H with \(2^H>K\). No two indices between 0 and K can then share the same H-bit word.

1. **Look at the old roots.** Replace X by \(a+2^dT\) in \(P_c\), divide its coefficients by \(2^v\) and reduce modulo two. The certificate requires a nonzero constant or a polynomial of degree one. [JetProof](JetProof.lean) checks the coefficients through \(\lfloor v/d\rfloor\), since the coefficient of \(T^i\) contains \(2^{di}\). [LinearDisk](LinearDisk.lean) proves that degree one gives a genuine binary root by Hensel lifting.
2. **Reserve an address if needed.** In the linear case the certificate gives \(x<2^H\) with \(x\bmod 2^d=a\), \(2^{v+H-d}\mid P_c(x)\), and either \(x\le c\) or \(x>K\). A normalized linear reduction has odd slope, and its value differences preserve the exact order of input differences. Thus only the word x retains degree one at depth H. All other words have degree zero. This costs at most \(H-d\) further powers of two. A constant reduction costs zero. [Refinement proof](RefineDisk.lean).
3. **Pay for every future factor at once.** Put \(t=\sum_{i=0}^{c}\min(d,v_2(a-i))\), using \(v_2(0)=+\infty\). This is a lower bound on the common order of \(B_c\) in every finer region. Require
\[
  v+H+\begin{cases}0&\text{constant},\\H-d&\text{linear}\end{cases}\le c+t.
\]
At any H-bit word the existing order is at most v plus the indicated extra cost. The next weight has order at least \(c+1\). Its correction is therefore too divisible to change the leading degree of the first summand. When the calculation advances one index, the product and the main term gain the same common power from that factor. The inequality continues to hold. [Propagation](Propagation.lean).
4. **Count distinct roots.** Each later index \(c<j\le K\) in the region increases the degree of its own H-bit word by exactly one, and no other word. The previously reserved word cannot collide with any such j. Every requested word therefore finishes with degree one. Different words certify different roots. [TailRoots](TailRoots.lean) · [CertifiedLeaf](CertifiedLeaf.lean).

For example the region 0 modulo 64 uses \(c=44,v=41,H=50\). The \(16\,906\,686\,068\,982\) indices in it start with 0, 64, 128 and so on. Index 0 belongs to the short polynomial. Its reduction has degree zero. Every later index contributes one root, for a total of \(16\,906\,686\,068\,981\) here.

## The tally

The [finite tree](ExampleTree.lean) partitions every address by reading the next bit. There are 148 final regions. The largest cutoff is 104. Each region has at most one index at or below its cutoff. Relative to its own interpolation index count, a region gives up that early index if present and adds back a root if the short reduction was linear.

| Early index in region | Old root reserved | Number of regions | Change per region |
| --- | --- | ---: | ---: |
| No | No | 96 | 0 |
| Yes | Yes | 41 | 0 |
| Yes | No | 8 | −1 |
| No | Yes | 3 | +1 |

There are \(K+1\) indices, 49 early indices and 44 reserved roots. [TreeCount](TreeCount.lean) proves the lower bound
\[
     (K+1)-49+44=K-4.
\]
The [two disjoint losses](FourMissing.lean) give the opposite bound. This is why the eight orange and three green regions in the reader yield a final shortfall of four relative to K. Those tile colors measure changes from the index count, while a degree loss compares a parent with its children.

The equality also exhausts every local inequality. [Addresses](Addresses.lean) proves the actual roots of each region are in bijection with its accepted words. [Lookup](Lookup.lean) follows the query through the tree. [AtK](AtK.lean) specializes the conclusion and provides three checked examples.

## Evidence boundaries

Both proof readers accepted the [exact count](../../receipt-archives/2026-12-22-room-a-stripes/ExactAudit.json) and [lookup](../../receipt-archives/2026-12-22-room-a-stripes/LookupAudit.json) in separate clean replays. The additional width example was compiled directly in Lean from the lookup theorem.

The Python search [proposes](compress.py) the 148 regions. Lean checks the stored data independently. A second [integer calculation](verify_tree.py) multiplies all the factors, uses synthetic division to omit one at a time, and translates every coefficient instead of truncating. Its [record](../../receipt-archives/2026-12-22-room-a-stripes/exact-count.json) contains the full table. The browser uses integer arithmetic and was [tested separately](reader.cjs). The browser itself is outside the formal theorem.

## Unresolved

The result is exact at this one K. The previous bound for the whole class \(K\bmod 2^{53}\) still allows further losses. No minimum allowance for a deficit of four is claimed. Other exact deficits and a rule for all allowances remain open.
