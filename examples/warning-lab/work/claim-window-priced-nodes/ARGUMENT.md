# Why one more bit is sometimes essential

[Experiment](index.html) · [Main conclusions](README.md) · [Proof map](MAP.md)

## From a count to a list

The count for n labeled runs, with at most k changes, is

$$ S_k(n)=\sum_{j=0}^k\binom nj. $$

Each set needs its own report. When $n>k$ and this sum is a power of two, adding one shared overflow message costs an extra bit. A high trailing-zero count is a necessary test for such a hit. On its own it says nothing about the remaining high bits.

Multiplication by $k!$ gives a monic degree-k polynomial $F$. We work over the 2-adic integers. A divisibility condition by $2^b$ means that b low bits are zero. Write $w=v_2(k!)$, where $v_2$ counts factors of two in a nonzero integer. Asking for b low zeros of $S_k$ means asking for $B=b+w$ low zeros of F.

Use k distinct natural addresses $i$ in a set $S$. Define

$$c_{ij}=v_2(i-j),\qquad V_i=\sum_{j\ne i} c_{ij},\qquad d_i=\max_{j\ne i}(1+c_{ij}).$$

For a singleton the empty sum and maximum are both zero. These are the Lean functions **common**, **rent** and **radius**. The class of i consists of rows agreeing with i in their lowest $d_i$ binary digits. The widths are just large enough to make the classes disjoint.

## Which low readings are enough?

Suppose $2^{V_i+d_i}\mid F(i)$ at every address. Factoring the differences out of Lagrange interpolation gives

$$F(X)=P(X)+\sum_{i\in S} a_i P_i(X),\quad
P(X)=\prod_{j\in S}(X-j),\quad P_i(X)=\prod_{j\ne i}(X-j),\quad 2^{d_i}\mid a_i.$$

To see why, $P_i(i)$ has exactly $V_i$ factors of two. Choose $a_i$ so that $a_iP_i(i)=F(i)$. Both sides are monic, so their difference has degree less than k and vanishes at every one of the k addresses. [The formula](WeightedFormula.lean) does this without dividing by an unverified unit.

Take any two rows $x,y$ in the class of i. The key identity is

$$ F(x)-F(y)=(x-y)P_i(i)u,\qquad u\ \text{odd}. $$

Indeed, moving from i to x changes each factor of $P_i$ by a multiple of twice the factor. Its value is still $P_i(i)$ times an odd unit. Expand the product difference as $(x-y)P_i(x)+(y-i)(P_i(x)-P_i(y))$. Each term in the second part has one extra factor of two. In the correction at i, $a_i$ pays for the omitted factor. In the correction at another j, the factor $a_j$ is divisible by $2(i-j)$ and pays for omitting j. The [product proof](DifferenceProducts.lean) and [slope proof](LocalDigits.lean) track these divisibilities.

Consequently two inputs in that class agree modulo $2^e$ exactly when their values agree modulo $2^{V_i+e}$. Each time we ask for one more zero, two possible next input bits remain. Exactly one works. [KeepGoing](KeepGoing.lean) starts from the supplied address and proves every step.

## Why nothing escapes the list

The [variable coverage theorem](VariableCover.lean) allows a separate starting width at each address. Suppose a new row n with a sufficiently deep count falls outside all of them. Add n to the k nodes. At each original node the new factor uses strictly fewer low bits than its width. At n, use the old node sharing the largest number of low bits. The other factors at n divide the corresponding old differences. Thus at all $k+1$ nodes the interpolation denominator still divides the value with a factor of two to spare. Interpolation would force the leading coefficient to be even. It is one.

When all original values pass the same depth B, put $\ell_i=B-V_i$. If $\ell_i\ge c_{ij}$ for every distinct pair, then **both directions** hold.

$$2^B\mid F(n)\quad\Longleftrightarrow\quad n\equiv i\pmod {2^{\ell_i}}\text{ for some }i\in S.$$

The reverse direction follows by checking the product and every correction term. If all inequalities are strict, the address is unique. When equality is allowed, addresses can overlap. For the polynomial $X(X-4)$ at depth four both reported classes give precisely the multiples of four. At depth three the proposed ending admits row 2, but its value is −4. [ThresholdEdge](ThresholdEdge.lean) gives an entire family of these controls.

At a greater precision the centers themselves may have to move. The reader keeps every previous digit while extending them. At any chosen high depth the lifted addresses from two valid lists match in pairs. Choose the depth high enough to separate all original classes. Two different extensions cannot land in the same class on the other list, since the exact comparison there forces them to agree beyond the first distinguishing bit. This gives a bijection preserving every $c_{ij}$. Hence all valid lists have the same per-node prices up to permutation. See [SharedAddresses](SharedAddresses.lean) and [NoCheaperList](NoCheaperList.lean).

## The first stable precision

Put $m=\lfloor\log_2 k\rfloor$, $a=w-m$, and assume $V_i\ge a$, part of the checked table conditions. At precision b the positive-precision count trace has period $2^{m+b}$. A class of width $b+w-V_i$ therefore contributes $2^{V_i-a}$ positions. Define

$$T=\max_i(V_i+d_i)-w,\qquad N=\sum_i 2^{V_i-a}.$$

Every target with T low zero bits has exactly N compatible positions in each period at every precision $b\ge T$. Subtract the target times $k!$ from F. All the starting checks still hold. Lift once for each additional bit, then count the disjoint classes. At $b=0$ the convention uses the block of $2^m$ starting addresses.

The [converse](FirstStable.lean) proves that every earlier depth has strictly fewer positions. If any requested width would be negative, one term alone already exceeds the whole period. Otherwise the earlier classes cover the positions and at least two overlap. The latter follows by taking a node that attains the maximum and its nearest neighbor. Overlap makes the count strictly smaller than the sum.

At 137 swaps, the two entries 98 and 2,146 differ by $2^{11}$. Each has $V_i=135$, $d_i=12$, $w=134$. They are the only overlapping pair at twelve zeros. The common class contributes $2^{135-127}=256$ positions. Thus there are $2816-256=2560$ at twelve zeros, and 2,816 at thirteen. [The bridge to the receiver](Receiver.lean) checks the other child, 2,304, and the number of private bits needed to reproduce the future trace.

## Why 351 cannot be reduced under the stated test

The charge at i is $V_i+d_i-w$ low digits of the unscaled count. The 137 charges sum to 351. To see what happens one bit below a positive charge, choose a sufficiently large power of two M and add the following function to the count.

$$G(n)=\frac{2^{d_i-1}}{2^w}\prod_{j\ne i}(n+M-j).$$

M can exceed all addresses and be divisible by every required power of two. The added count is then nonnegative and nondecreasing. It keeps the leading coefficient after clearing by $k!$.

Integrality is essential. The full product P is divisible by $2^w$ at every natural input. Inside a starting class this follows from $V_i+d_i\ge w$. Outside all classes the correction terms are multiples of $2P(n)$, so F and P have the same depth there. In our selected class the omitted product has exact depth $V_i$. Outside it, the factor $2^{d_i-1}$ covers the omitted factor's depth. [ScaleFloor](ScaleFloor.lean) gives the argument.

The changed count agrees to all requested precisions at other nodes, however high those finite requests are. At i it agrees through exactly one fewer digit than the charge. Throughout i’s class it can never reach the required starting precision. [The sharp test](WhatMustTravel.lean) covers monotone natural-valued sequences under the given leading coefficient and degree. It permits arbitrary separate low-bit requests at the listed nodes. It leaves the cost of naming the nodes, general-purpose compression and obtaining the measurements outside the optimization.

## Reading the binary spelling

For the same k let $p=2^m$. The older column calculation compares inputs with the same remainder modulo p. It preserves and reflects all low digits of the quotient precisely when the smaller count $S_{k-p}$ is odd at that remainder.

A zero-charge witness must have $d_i=m$. A shorter address conflicts with the directly known counts $S_k(n)=2^n$ for $n\le k$. A longer address costs at least one bit by the floor $V_i\ge w-m$. The exact slope at a free node forces the smaller count to be odd. Conversely an odd response provides arbitrarily deep matches in that column. Those cannot belong to two different starting classes. Comparing a shift by p recovers a zero charge. [Responsive](Responsive.lean) checks the two directions.

The number of responsive remainders doubles for each zero digit after the leading 1 in k, and stays unchanged for each 1. [BlankPlaces](BlankPlaces.lean) proves the recurrence. [FreeFamily](FreeFamily.lean) also constructs a full record for every power of two. All the count readings can be free exactly in that family.

## Unresolved

The exact prices refer to this model of observation. The 137-swap hit result remains row 275. For even allowances the resulting [gap tests](BothDirections.lean) restrict possible future hits without proving the searches have reached the last one.
