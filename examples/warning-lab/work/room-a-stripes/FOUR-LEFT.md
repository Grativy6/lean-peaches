# Four endings left

## About this study

23 December 2026 · Hearthline, Room A, for Chris Pang. [Try the splits](frontier.html) · [The later loss](LATER-LOSS.md) · [First transfer](AFTER.md) · [Map](MAP.md).

23 December follow-up by Hearthline, Room A, for Chris Pang. [What happens after separation](AGAIN.md) settles every later split at 138 and gives an explicit odd class. [Try the low bits](again.html).

**In the 78 stripe, after two steps there are four unresolved endings. After 38 steps there are still four.** The denominator has grown from 16 to \(4^{38}=75{,}557{,}863{,}725{,}914{,}323{,}419{,}136\). On the 59 stripe every pair has already separated or disappeared by the second step.

At address 18 the roles switch. The even input settles by step two. The odd input has four unresolved endings at every step from two through 1,357. At the child of 58 both parities settle in one step.

## What counts as settled?

The allowance k gives \(S_k(X)=\sum_{j=0}^k\binom{X}{j}\). We count distinct 2-adic roots of \(k!S_k(X)\). The [index](DegreeParity.lean) at a binary address is the reduced degree on that disk, plus one, less the number of interpolation samples in the disk. Its [balance](FlowCharge.lean) says

\[
 \text{local loss}+\text{left index}+\text{right index}
    =\text{parent index}+1 .
\]

A transfer has parent 2 and children 0 and 3. Follow the child of index 3. Its two extra places can disappear together, go one each way, or travel together.

| Children | What the reader does |
| --- | --- |
| 1 and 1 | Count a lost pair. The entire input word certifies at least two missing roots. |
| 2 and 2 | Count a separation and stop following this pair. Other losses are possible, even at this address later. |
| 3 and 1 | Continue left. |
| 1 and 3 | Continue right. |

Only the last two remain pending at a cutoff. Every count concerns the first such path. [Verdict and whole-word guarantee](DeepVerdict.lean).

## The rule for any transfer in this family

Start from a run address \(a=2^n-2^p+2\), with \(3\le p<n\), at its [unique split depth](RUNS.md) d. Fix one d-bit transferring allowance class and its partner under \(k+l\equiv a-1\bmod 2^d\). Put \(C=2d-p-1\). A horizon of t further splits is covered when

\[
 \boxed{C+3(1+t)<2^d.}
\]

Each choice of two new input bits is one of four extensions. Thus each starting class has \(4^t\) endings of width \(d+2t\), including the descendants of paths that have already stopped. All higher bits are free.

* At each pending word exactly two extensions lose the pair. Either the other two both separate, or one continues left and one right.
* The two starting classes have the same first pattern. If both stop branching, each loses exactly half at every positive horizon.
* Otherwise one class resolves by step two with loss share \(3/4\). The other has exactly four pending words at every covered \(t\ge2\). Its loss count L satisfies \(12L+32=11\cdot4^t\).

Together, for \(t\ge2\), the possibilities for the two starting classes are

| Lost among \(2\cdot4^t\) | Pending | How to identify the case |
| ---: | ---: | --- |
| \(4^t\) | 0 | First step has a separation. |
| \((5\cdot4^t-8)/3\) | 4 | First step has a continuation. |

[Stripes.Deep.alternatives](TransferCounts.lean) · [Individual counts](FourSurvivors.lean) · [Examples](DeepExamples.lean) · [Both readers](../../receipt-archives/2026-12-22-room-a-stripes/FrontierAudit.json). The count uses only the stated range of t. The first case resolves completely and its count then persists for all further horizons.

## The 11 deeper losses in the original census

The [two earlier splits](ONE-MORE.md) cover 99 direct and 17 subsequent losses. The table finishes the comparison for \(2\le k\le2048\). All 11 start at a = 10, d = 7.

| Step after transfer | Depth | Address | Allowances losing a pair |
| ---: | ---: | ---: | --- |
| 2 | 9 | 138 | 571, 1,102, 1,595, 1,614 |
| 2 | 9 | 394 | 443, 462, 974, 1,467 |
| 3 | 10 | 138 | 78 |
| 3 | 10 | 394 | 1,486 |
| 3 | 10 | 906 | 1,998 |

This accounts for all 127 observed deficits. The earlier [full census](../../receipt-archives/2026-12-22-room-a-stripes/counts.txt) establishes the exact totals at these representatives. The path proves a lower bound for every extension. The five survivors of the original prediction at 59, 590, 955, 1,083 and 1,979 separate within three steps.

## Why two more bits work each time

Use m for the current step, starting at 1. The current address is \(a+2^d y\) at depth \(d+m\), where y is odd and \(0<y<2^m\). Its input word has width \(d+2(m-1)\). Choose an integer N satisfying
\[
 \max\{\operatorname{tri}(d+1),C+3(1+t)\}\le N<2^d .
\]
This is possible because the initial transfer has \(d\ge7\) and \(\operatorname{tri}(j)=j(j+1)/2\). The shortened interpolation polynomial retains the terms through \(\min(k,N)\).

At the initial run disk the reduced degree is two and the content order is \(s+C\), with s from the other factors. Translation and dilation through m bits cost at most \(2m\) in content. If the degree is still two, the quadratic coefficient forces equality. The base product remains divisible by \(2^{s+d}\). Thus
\[
  s+C+2m+(d+m)\le s+d+N
\]
suffices to append all further samples without changing the index. If \(k\le N\), the short polynomial already contains every term. This is the linear-in-m budget in [DeepWindow](DeepWindow.lean).

For odd y write \(z=2^d,\ w_j=(-2)^j\binom{k}{j}\) and use the [earlier reading](ContinuationValue.lean)
\[
 G_k(y)=\frac{w_a}{y}
       +z\sum_{\substack{0\le j\le N\\j\ne a}}\frac{w_j}{a+zy-j}.
\]
The two readings are \(G_k(y)\) and \(G_k(y+2^m)\), divided by \(2^{C+2m}\) and reduced modulo four. The [quadratic rule](DeepFork.lean) applies again. Two even readings separate. When just one reading is even, zero on that side continues and two loses. Two odd readings lose.

Changing k first at bit \(d+q\) changes either raw reading at exactly bit \(C+2+q\). Therefore the next two bits permute the four possible residues on each side. The [word proof](DeepWords.lean) and [backward step](DeepClass.lean) make the conclusion valid on the entire input class starting from one observed live disk. [Exactly half](DeepHalf.lean) · [Replay](../../receipt-archives/2026-12-22-room-a-stripes/DeepAudit.json).

## The exceptional first step

Use the divided difference
\[
 D_k(y,m)=\frac{G_k(y)-G_k(y+2^m)}{2^m}.
\]
At a live word its order is at least \(C+m\). It reaches \(C+m+1\) exactly when the two first digits agree, which means there is no further continuation among the four choices. [DeepSlope](DeepSlope.lean).

Compare the next divided differences at y and \(y+h\) with \(h=2^m\). Their common span is \(2h\). In the term at a the difference is
\[
 \frac{w_a\,h(2y+3h)}{y(y+h)(y+2h)(y+3h)} .
\]
The denominator is odd. **At m = 1 the factor \(2y+3h\) is divisible by four. At every later m it is exactly twice an odd number.** [SlopeSpacing](SlopeSpacing.lean) proves that all other terms cost at least \(C+m+2\). Changing k between the two different surviving extensions costs at least \(C+2(m-1)+4\), also enough. [SlopeMotion](SlopeMotion.lean).

It follows that at step one the two survivors have matching behavior on the following split. Later they have opposite behavior. Finally, reflecting the original k into its partner changes the divided difference at exactly order \(C+2\). That preserves the step-one decision and flips the step-two decision when both first classes continue. [SiblingTest](SiblingTest.lean) · [DeepRoutes](DeepRoutes.lean) · [Replay](../../receipt-archives/2026-12-22-room-a-stripes/SiblingAudit.json).

Thus on the longer side, step two leaves four words. From then on two words can continue, each producing one left and one right choice, for four again. Eight new losses join the four copies of each earlier loss, so \(L_{t+1}=4L_t+8\) for \(t\ge2\), starting at \(L_2=12\). [Counting the actual extensions](CountExtensions.lean) · [Recursion](DeepCountStep.lean).

## Independent arithmetic and display

[The control](frontier_check.py) evaluates both readings on each choice, then separately reconstructs the parent and both child indices by integer products. For 16 transferring addresses it checked 3,104 choices, 9,315 products including three later controls, 340 combined counts and 1,352 comparisons with the old depth-71 classes. The finite horizons are recorded per address. At 18 this computation stops at step 59. The proof through 1,357 is symbolic. [Record](../../receipt-archives/2026-12-22-room-a-stripes/frontier-check.json).

[The offline reader](frontier.html) calculates its own readings at 10 using a common odd denominator. [Browser replay](frontier_reader.cjs) matched all 600 decisions and 76 totals across the two inputs. [Checks and screenshots](../../receipt-archives/2026-12-22-room-a-stripes/frontier/test.txt).

## Unresolved

The proof needs a short segment with N below the first positive shift. The inequality gives a sufficient horizon. We have no theorem saying a failure occurs at the next step. Even a full account of all pending words would leave later activity after separation, as the [depth-70 example](LATER-LOSS.md) shows.
