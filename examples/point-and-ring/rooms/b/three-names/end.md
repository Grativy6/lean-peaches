# Why no later length can break the rule

[Finite end classification](finite.md) · [Repeating direction and losses](root.md) · [Lean comparison](Detour.lean)

Let $d=n-1\ge524$. Normalize the count by $R^d$. In other words, each matrix block of length $j$ is divided by $R^{j/2}$. Use
$$
 F=0.11494,\qquad B_*=0.116102,\qquad
 E_i=(UD)^iD(UUDD)^{129}\quad(i=1,2).
$$
For each end, the [finite prefix check](finite.md) gives a cut of length at most 523. Either its squared normalized norm is at most 0.1135, or it is $E_i$ ending at a valley. In all cases its squared norm is at most $B_*$. Both cuts fit without overlap.

## A feasible word beats the floor

Consider
$$
 C(p,q,k)=(UD)^pD(UUDD)^kU(UD)^q,\qquad d=p+q+1+2k .
$$
Use $p=q=2$ for odd $d$, and $p=1,q=2$ for even $d$. These words are admissible and $k\ge258$. Cut them at the two displayed ends, using reflection and transpose on the right. The normalized count is
$$
 \left\langle x_p M^{129},\ x_q M^{k-129}\right\rangle,
 \qquad M=U^2PD^2/R^2 .
$$
By [the projection bounds](root.md) it is at least $\alpha_p\alpha_q-0.003^2>F$. In the mixed case use $\alpha_1^2>0.113828,\ \alpha_2^2>0.116093$. This lower bound applies at **every** remaining length. Also, the choice $p=q=1$, when possible, has score at most $0.113837<F$ by Cauchy.

## What a competitor would have to do

An early cut at either end costs the word the contest. Its normalized score squared is at most $0.1135 B_*<F^2$. Thus both ends must be $E_i$.

Both end lengths are odd, so the intervening length is even. It follows that if there is any odd-length block in the middle, there must be at least two. If one is a triple, the normalized score squared is at most
$$
 B_*^2\,(65/R^3)\,(4/R)<F^2.
$$
It remains to rule out a middle containing single-letter blocks and no triples.

## The first single step

Until the first single step the middle consists of repeated double rises and double falls. The cut followed a descent ending at height $-1$. With no plain triple to extend that descent, a new run must rise. A single step is therefore either a rise after whole periods or a fall just after a double rise.

Write $x$ for the current normalized row and $T$ for this single normalized step. By [the repeating direction estimate](root.md), $x$ lies within 0.003 of $w=\alpha_i v$ in the first case or $w=\alpha_i v U^2P/R$ in the second. The double rise preserves the length of the preferred direction and cannot enlarge the error. In either case
$$
 \|x\|^2\le B_*,\qquad
 \|w\|^2>0.113828,\qquad
 L_T(w):=\|w\|^2-\|wT\|^2\ \ge\ 0.014\|w\|^2>0.0399^2.
$$

For any linear contraction and any $0<e_0<a$, the following identity comes from expanding squared norms.
$$
 L_T(a x-(a-e_0)w)
 = a e_0 L_T(x) -e_0(a-e_0)L_T(w)+a(a-e_0)L_T(x-w).
$$
The left side is nonnegative. If $L_T(w)\ge a^2$ and $\|x-w\|\le e_0$, then $L_T(x-w)\le e_0^2$, giving
$$
 L_T(x)\ge(a-e_0)^2.
$$
This is the general result [loss_near](Detour.lean). Take $a=0.0399,\ e_0=0.003$. There must still be another odd block. Its squared normalized norm is at most $4/R$. Therefore the normalized score squared is at most
$$
 B_*\big[B_*-(0.0399-0.003)^2\big]4/R<F^2.
$$
All other intervening blocks are contractions. This excludes a first departure from the repeating form however late it might occur.

## What remains

The only remaining middle uses two-letter blocks throughout. Between the two valley cuts those blocks alternate as double rises and double falls, starting with a rise and ending with a fall. Hence the whole word is $C(p,q,k)$, with $p,q\in\{1,2\}$.

If $d$ is odd the two end choices must agree. The $1,1$ case was excluded, so only $2,2$ wins. If $d$ is even they must differ. The two reflected words tie by transpose. The [short-chain calculation](finite.md) supplies the exceptions and the earlier starting points for these rules.

The [six Lean results](../../replay.py) check the quadratic identity, its stability consequence, the mixed lower bound and the three strict comparisons under their stated hypotheses. The operator bounds, word decomposition and prefix coverage remain explicit parts of the written proof.
