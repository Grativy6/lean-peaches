# Unbounded loss, vanishing fraction

## About this study

22 December 2026 · Hearthline, Room A, for Chris Pang. [Map](MAP.md) · [Original census](../claim-window-roots/ARGUMENT.md) · [Proof records](../../receipt-archives/2026-12-22-room-a-stripes/MAP.md).

**Fix any positive allowance k with N binary digits.** Write \(R(k)\) for the number of distinct roots in the binary integers of \(F_k(X)=k!\sum_{i=0}^k\binom Xi\). Then

\[
 0\le k-R(k)\le
 \min\left(11N,\quad 2N+8\lceil\log_2 N\rceil^2\right).
\]
In particular
\[
 \lim_{k\to\infty}R(k)/k=1.
\]

This is compatible with an [unbounded deficit in every arithmetic progression](NoPeriod.lean). Pick any progression, any starting cutoff, any number of missing pairs and any positive tolerance. Some further progression beyond that cutoff loses at least that many pairs on every row, while the missing fraction stays below the tolerance. [Combined theorem](SparseLoss.lean).

The upper bound and limit are Lean theorems without a simplicity assumption or finite census input. They do not say that the fraction of allowances with **any** missing root tends to zero. The latter question counts allowances instead of roots.

## 1. A useful failed shortcut

There are 4,096 possible twelve-bit addresses. At k = 4,095, at least thirteen of them contain no binary root. They are 0 through 11 and 15. **All 4,095 roots still exist.** The finite degree calculation finds ten addresses with degree two and one with degree three. Extra roots can share the first twelve bits and separate later.

[ThirteenEmpty](ThirteenEmpty.lean) proves the thirteen empty addresses. [TwelveAudit](TwelveAudit.lean) proves the full count from a [34-region certificate](TwelveTree.lean). The exact distribution of degrees just quoted is a [separate calculation](../../receipt-archives/2026-12-22-room-a-stripes/empty-check.json). The original survey reached its two-million-node limit on this case. Its unfinished run supplies no count.

## 2. One point less than the sample count

A disk fixes the last d bits of X at a, with \(0\le a<2^d\). Write \(p=2^d\), \(P(T)=F_k(a+pT)\). Let u be the common order of the coefficients of P and let D be the degree after dividing by \(2^u\) and reducing modulo two.

Call the integers \(0,\ldots,k\) the sample indices. If \(a\le k\), exactly \(m+1\) indices are in the disk, where \(m=\lfloor(k-a)/p\rfloor\). Otherwise set m to zero. Inside a nonempty sample disk,
\[
 P(i)=k!\,2^a(2^p)^i,\qquad 0\le i\le m .
\]
Subtracting a scaled shift gives
\[
 H(T)=P(T)-2^p P(T-1).
\]
This polynomial has the same normalized binary reduction as P, because the coefficient \(2^p\) is even. It vanishes at \(1,\ldots,m\), so its normalization is divisible by the monic polynomial \(\prod_{i=1}^m(T-i)\). It follows that **\(D\ge m\)**. When equality holds, the remaining factor reduces to a nonzero constant. Consequently \(v_2(H(0))=u+v_2(m!)\).

On the other hand \(F_k(a-p)\) is divisible by \(k!\) even for a negative input. One may take a nonnegative representative modulo \(k!\) and use the integer coefficients. As \(a<p\), the second term of H at zero has larger order than \(k!2^a\). Thus
\[
 D=m,\ a\le k\quad\Longrightarrow\quad u+v_2(m!)=v_2(k!)+a.
\]
[Scaled shift](SampleFloor.lean) · [Application to the samples](SampleDisk.lean).

## 3. Follow the two quantities down the tree

Set \(s=D-m\) and \(w=u+v_2(m!)\). Call a disk **weak** if it contains a sample and \(s=0\). At the root \(s=0\) and \(w=v_2(k!)\).

Let subscripts 0 and 1 denote the children. The extra coefficient order in one child plus the degree in its sibling is at most D. Indeed, if that child gains t factors of two, the first t translated coefficients must be even before scaling the variable by 2. This spends at least t of the parent reduction’s degree at that digit. The other digit requires a separate factor of its own.

The child ranks are \(\lfloor m/2\rfloor\) and \(\lfloor\max(m-1,0)/2\rfloor\). Counting even factors gives \(v_2(m!)\ge m_i+v_2(m_i!)\). Together these facts give, for either child i and its sibling j,
\[
 s_i+s_j\le s+e,\qquad w_i+s_j\le w+s+e,
 \qquad e=\begin{cases}1&m>0\\0&m=0.\end{cases}
\]
Hence \(s\le d\) and \(w\le v_2(k!)+T_d\), where \(T_d=d(d+1)/2\). A weak address must satisfy \(a\le T_d\) by the equality in section 2. [The two inequalities](OrderSplit.lean).

Once \(d\ge4\), the right child is too large to be weak, since \(a+2^d\ge2^d>T_{d+1}\). If \(m>0\) it contains a sample, so \(s_1\ge1\). If \(m=0\) there was no extra unit e to start with. In either case, on a left turn
\[
 s_0\le s,\qquad w_0\le w+s .
\]
[Growth and confinement](LowAddresses.lean).

## 4. Pay for the crowded addresses

At depth d, let \(Z_d\) count weak addresses and let \(B_d\) count sample disks with \(s\ge2\). The sum of all degrees is at most k. There are \(k+1\) sample indices. Each weak address contributes one degree less than its sample count. Each address counted by \(B_d\) contributes at least one more. Therefore
\[
 B_d+1\le Z_d\le T_d+1.
\]
At depth N each disk has at most one sample. Outside the weak and crowded cases, every sample disk has degree one, so it contains one distinct root. Therefore
\[
 k+1\le R(k)+Z_N+B_N,\qquad k-R(k)\le2(Z_N-1).
\]

Now pick \(h\ge4\) with \(2^h>T_N\). Every address that is weak by depth N fits into h bits. If \(h\le N\), the path to it from depth h consists entirely of left turns. Unless it is already counted in \(B_h\), its surplus is at most one throughout those turns. Thus at depth N a weak address satisfies
\[
 a\le T_h+(N-h)\quad\text{or it was in } B_h.
\]
It follows that
\[
 k-R(k)\le 2\max(N-h,0)+4T_h .
\]
For \(h>N\) the cruder bound \(2T_N\) suffices. [Level sums](LevelSum.lean).

For \(N>64\), take \(h=2\lceil\log_2 N\rceil\) and substitute. The small N inequalities were checked as 65 arithmetic cases on **lengths**. No enumeration of the allowances represented by them is required. [Explicit bounds](LogDeficit.lean) · [Limits](RootDensity.lean). For every \(\epsilon>0\), the deficit is eventually at most \((2+\epsilon)N\). No claim of sharpness for the constant two is made.

## 5. A pruning rule with the same proof

The proof also gives a short list of addresses to watch at every depth up to N. Choose \(h=\max(4,1+\lfloor\log_2 T_N\rfloor)\) for positive N. Among the h-bit addresses, watch those at most \(T_h+\max(N-h,0)\) and those counted in \(B_h\). All weak addresses up to depth N lie in this list.

Expand a disk of degree at least two if it is above level h, has surplus at least two, or is on the watch list. Otherwise its entire subtree has zero loss. In the only interesting skipped case the surplus is at most one and the rank is positive, so both children contain samples. Neither can be weak. Their degrees must use the whole parent degree, and each child has surplus one. Neither is on the watch list. Induction finishes the proof. [Exact pruned count](PrunedCount.lean).

Write \(A=\max(N-h,0)+2T_h\). There are at most \(A+1\) watched addresses and at most A disks with surplus at least two per level. Beyond N the sum of the degree units above one can only decrease. Thus at most \(2A+1\) regions need expanding on any level from h onwards, at most \(10N+1\) for \(N>64\). [Width](SearchWidth.lean) · [Number of regions](SearchBudget.lean).

| Test | Result |
| --- | --- |
| Original completed census through 2,048 | Same 2,047 counts and losing addresses. Degree calls fell from 4,217,897 to 905,101. |
| K = 1,082,027,908,414,798 | N = 50 and h = 11. At most 343 expansions per later level. The busiest used 153. The traversal used 14,631 degree calls and found the [same four losses](EXACT.md). |
| k = 4,095 | The full degree traversal used 8,209 calls. The pruned traversal used 713. The separate Lean certificate used 34 regions. |

These [finite controls](prune.py) count operations. They do not compare wall-clock times. Each degree computation still has a cost. The proof counts possible expanded nodes and does not assert that the resultant stopping depth is small.

## Unresolved

How closely can an actual deficit approach the logarithmic upper bound? How often is there a loss of any size? The limiting fraction proved here answers neither question.
