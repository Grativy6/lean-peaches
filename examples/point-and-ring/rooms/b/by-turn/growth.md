# Counting on a long line

[The response rule](rule.md) · [Codec](turns.py) · [Forward and backward checks](../../EVIDENCE.md)

## The price on the original clock

Let $m\ge2$ be fixed, $n$ the number of pressure links, $N=n(n+1)/2$ the number of turns and $q=m+1$. Each source originally supplied something. Allow one local exclusion per turn, arbitrary live links and up to $k$ globally ignored interval names. For fixed $m,k$ the minimum fixed width is
$$
 N\log_2 q + 2k\log_2 n+O_{m,k}(1).
$$
There is a polynomial of degree $2k$ behind the second term. The calculation below uses the earlier [closure description](rule.md).

A closed set $H$ contains every turn filled by the rule applied to $H$. Equivalently every interval outside $H$ contains at most $k$ members of $H$. For nonempty $H$, each of the other $N-|H|$ intervals is absent or has a sole named supplier. Every choice is realized by assigning everyone to each turn in $H$. Empty $H$ requires all names to appear at least once. The exact count is
$$
 \sum_{H\ {\rm closed}}q^{N-|H|}
 +\sum_{j=1}^m(-1)^j{m\choose j}(q-j)^N .
$$
The second sum corrects the empty case by inclusion-exclusion.

For one ignored interval and three people on 137 links this gives **18,919 bits**. Using two bits for every optional slot would take 18,906 bits. The 13 extra bits here are a comparison of fresh capacities. They do not specify an update protocol for a previously fixed bitmap.

## Computing and decoding when $k=1$

Process the turns ending at link $j$ from the largest left endpoint downwards. After row $j-1$ remember just the two greatest left endpoints $a\ge b$ of permanent turns seen so far, with repetition and zero padding. A new interval $[i,j]$ contains at least two earlier permanent turns exactly when $i\le b$. The rest of this row is then filled. Otherwise there are $q$ optional responses or a new permanent turn, which updates the two greatest endpoints.

Write $W_j(a,b)$ for the number of completions before row $j$, including the empty case for now, and put $U=W_{j+1}$. Then
$$
 W_j(a,b)=
 \sum_{i=b}^{a}q^{j-i}U(a,i)
 +\sum_{\ell=a}^{j-1} q^{j-\ell-1}
   \sum_{i=\ell+1}^{j} U(i,\ell).
$$
In the first sum $i=b$ means no new visible permanent turn. Higher $i\le a$ means the first such turn ends the row choices. In the second sum the greatest new endpoint $i$ exceeds $a$. The next greatest is either the old $a$ or a second new endpoint $\ell>a$. The ordinary slot counts give the powers of $q$. Start after the last row with one completion.

Each row uses two families of suffix sums. Counting uses $O(n^3)$ integer operations and $O(n^2)$ working integers. Sizes of the integers grow. [long.py](long.py) independently adds histories forward. Its counts agree with the backward recurrence, including at 137 links. Enumeration of the closed sets agrees on small chains.

The [codebook](turns.py) places feasible words with no permanent turn first. For other words it subtracts the all-optional completions until the first permanent appears. It ranks each row by the pattern of visible permanent positions, then the ordinary base-$q$ digits, then the rest of the chain. It recomputes intermediate layers by bisection to avoid storing all layers. The decoded forced entries are responses, never restorations of unknown names.

## Why the extra term is logarithmic

Use coordinates $(i,n+1-j)$ for interval $[i,j]$. These are positive lattice points in $x+y\le n+1$. Containing intervals have smaller coordinates. Write $A_h(n)$ for the number of closed sets of size $h$. If a point is absent, at most $k$ occupied points dominate it in the product order.

For fixed $h$, at most $k$ occupied points can have first coordinate exceeding $h$. Otherwise all $h+1$ points $(1,1),\ldots,(h+1,1)$ would have to be present. The same holds for the other coordinate.

For $n\ge2h$, the square $[1,h]^2$ is available. Fix the subset occupied within it. For the remaining points retain every small coordinate and replace each coordinate greater than $h$ by a common symbol. Feasibility of the closure conditions is now independent of $n$. For a missing point inside the square, comparisons with a large coordinate are automatic. Outside the square at most $k$ occupied points can dominate any point.

For a group of $s$ points having one fixed small coordinate $i$ and one large coordinate on a given side, there are ${n+1-i-h\choose s}$ choices. For $s$ points with both coordinates large, the factor is
$$
 { (n-2h)(n-2h+1)/2 \choose s}.
$$
Multiplying the factors gives a polynomial of degree at most the number of large coordinates, hence at most $2k$. Sum over compressed patterns. This gives $A_h(n)=P_h(n)$ for $n\ge2h$. The empty case gives 1.

To justify summation over $h$, we also need a uniform count of the compressed patterns. Let $D$ be the largest downward-closed subset of $H$, namely the points whose entire lower rectangle lies in $H$. A shape of area at most $h$ has at most $\sqrt{2h}$ maximal corners, since $s$ such corners force at least $s(s+1)/2$ points. It has at most one more minimal outside corner, as follows by listing the horizontal and vertical steps of its boundary. Restriction to the triangular board can only discard outside corners.

Every minimal outside corner of $D$ is absent from $H$. Otherwise its full lower rectangle would be present. Every point of $H\setminus D$ dominates such a corner, so there are at most $k(1+\sqrt{2h})$ of them. Describe $D$ by its maximal corners, all with small coordinates. Describe the remaining points by small coordinates or the common large symbol. This costs at most
$\exp(O_k(\sqrt h\log(h+2)))$ patterns. The same upper bound applies to actual compressed patterns even if $n<2h$.

The actual counts and the polynomial evaluations are therefore bounded by that subexponential factor times $O_k((n+2h+k+1)^{2k})$. For the polynomial extension to small $n$, use the ordinary falling-product expressions for the binomial coefficients. The series
$$
 P(n)=\sum_{h\ge0} q^{-h}P_h(n)
$$
converges coefficientwise by the same finite-degree bounds. In the actual normalized sum only $h>n/2$ can differ. For any $q^{-1/2}<\theta<1$, the geometric weights dominate both the subexponential factor and the fixed powers on that tail, giving $O_{m,k,\theta}(\theta^n)$. The nonempty-source correction is exponentially small in $N$.

The leading coefficient is positive. For $k>0$ every $k$-element subset is closed, contributing $q^{-k}{N\choose k}$, and no individual polynomial has negative leading coefficient. For $k=0$ use the empty term. Taking the binary logarithm and rounding gives the stated width. Small fixed-size controls test the polynomial degrees separately. The proof of the limit is by hand.

## What retiming changes

With all corrected clocks allowed, split the $n+1$ ticks into consecutive left and right halves. Use any subset of the $D=\lfloor(n+1)^2/4\rfloor$ crossing turns as permanent. There are no composable pairs among them. Thus no missing turn is forced by the return-path closure. Every other response is free. Omitting the empty permanent set gives at least
$$
 (q+1)^D q^{N-D}-q^N
$$
distinct reports. This adds a quadratic term above $N\log_2 q$ even before counting the other permanent sets. For 137 links and three people the lower bound is 20,439 bits. It is a fresh cost. The separate [18,091-bit construction](six-bits.md) concerns updates when two earlier report families are already known.
