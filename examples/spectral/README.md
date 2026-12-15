# The last sign

[Try the experiment](index.html) · [Algebra in Lean](Contact.lean) · [Axiom check](Audit.lean) · [Integer checks](check.py) · [Workshop](../index.html)

Take three rational marks with slopes **306, 595, 17**. Now change just the last slope to **−17**. Each slope has the same absolute value as before. For the spectral measurement below, every single result and every pair result also stays the same. All three together distinguish the two lists.

| Selected slots at 17 | Positive last slope | Negative last slope |
|---|---:|---:|
| Empty or one | 0 | 0 |
| 0, 1 | 17 | 17 |
| 0, 2 | 1 | 1 |
| 1, 2 | 1 | 1 |
| 0, 1, 2 | **19** | **18** |

These are weighted **pivot sums** per unit of base mass, in units of $\log(17)/17^2$. The scalar contact for all three is 19 in those units. After subtracting half the contact, **twice the gain** reads 19 or 17. The table records totals on subsets. Keeping the signed slopes themselves would separate the lists immediately.

## Where the question comes from

OpenAI’s [Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf#page=10), December 14 edition, [source](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1099-L1118), defines the weighted pivots in §2.1, equation (2.2). In §2.2, Example 2.3 shows two slots whose joint result detects information their separate results miss. Equation (2.7) bounds the cost of separating a partition of the slots.

Our question is how much can still be missing **after reading every proper subset**, including overlapping groups. Below is a derivation from the local machinery of §2.2. This sharpens the description of a lost observation. The constants in the paper’s global Theorem 2.1 stay unchanged.

## An overlap bound

Fix a prime $p$, a place over it, a base frequency and the input lattice, including the shifts. For a set $S$ of whole slots let $D(S)$ be the sum of weighted pivots with only those tests present. Keep the order $a_s$ at each included slot. For distinct slots put $\kappa_{st}=p^{-\max(s,t)}\log p$. Write

$$
K(X,Y)=\sum_{s\in X,t\in Y} a_s a_t \kappa_{st}
$$

for disjoint sets. Then for **any** two sets $A,B$,

$$
0\le D(A\cup B)-D(A)-D(B)+D(A\cap B)
\le K(A\setminus B,B\setminus A).
$$

**Proof.** Process the intersection first, then the left-only slots, then the right-only slots. The weighted sum is independent of admissible order by Lemma 2.2. Compare each right-only pivot to its value with the left-only block omitted, keeping all common and preceding right conditions. Its domain shrinks, so it cannot decrease. For the upper bound take a minimizing column from the shorter run. Multiply by $\prod_{s\in A\setminus B}\xi_s^{a_s}$. This preserves the input lattice and every preceding zero, enforces all omitted tests, and at the right slot multiplies the layer output by the evaluation of that product. Its weighted price is exactly the sum of the contacts with the omitted layers, by (2.5). Sum over the right layers. The real-shift case follows by the same continuity as in the paper. This also integrates with $dR(u)$ on fixed pieces. No mark, shift or flag weight is refitted when taking a subset.

For the gain $G=D-C/2$ the same mixed difference lies between $-K/2$ and $K/2$, because the scalar contact $C$ is a pair sum. This explicitly subtracts the shared block once. It recovers the two-block case of (2.7) for disjoint groups.

## Exact worst-case loss

Use **one layer** at each of $k+1\ge2$ slots $s_0<\cdots<s_k$. Given every proper-subset pivot sum, the full sum varies over an interval of diameter at most

$$
p^{-s_k}\log p.
$$

Indeed, use the two panels missing $s_k$ and missing $s_0$. Their intersection is known. The overlap bound leaves exactly one contact in the error term. The same diameter holds for the possible gains. It bounds the spread of possible values without asserting they fill the interval.

**This bound is attained.** Take zero local shift and an odd prime. Put $x=p^{k-1}$ and use rational marks $[1:t_i]$ with

$$
t_i=x+(i+1)p^k\quad (0\le i<k),\qquad t_k=+x\quad\text{or}\quad -x.
$$

All marks within either list are distinct. The Euclidean heights for the identity metric agree position by position. The next argument computes the local sums from the evaluations, including the effect of the sign.

### One shear for the entire positive list

Use the paper's ring $A=A_{\rm inf}$, its surjections $\theta_s:A\to\mathcal O_{\mathbf C_p}$ and generators $\xi_s$ of their kernels. For $i<j$, $\theta_{s_j}(\xi_{s_i})$ is $p$ times a unit by (2.5). In this paragraph indices are in increasing slot order. There is an $F\in A$ with $\theta_{s_i}F=t_i$ for the entire positive list.

Here is the interpolation argument. Subtract the common value $x$. For any $k+1$ targets divisible by $p^k$, lift the first divided target to $b\in A$ and start with $p^k b$. At every later slot divide the residual by the evaluation of the first kernel generator. The new targets are divisible by $p^{k-1}$. Interpolate these on the remaining slots by induction, multiply the result by the first generator and add it back. The single-slot base case is surjectivity. Finally restore $x$.

Change column coordinates to $(y_1+Fy_2,y_2)$. The determinant is one and the zero-shift input is $A^2$. In the new coordinates every earlier row reads the first coordinate. The last reads that coordinate plus either zero or $-2x$ times the second.

### Where the lost unit appears

Choose any $r$ earlier slots. Vanishing there cuts out the product of their kernel generators on the first coordinate. To see this, factor out the earlier generators in order. Each evaluates to a nonzero element at the next slot, so cancellation in the target domain permits the next factor. Conversely the product vanishes at every chosen slot.

At the last slot the first coordinate therefore ranges over $p^r\mathcal O_{\mathbf C_p}$. The second is free. With the positive sign the output ideal is unchanged. With the negative sign it is

$$
p^r\mathcal O_{\mathbf C_p}+(-2x)\mathcal O_{\mathbf C_p}
=p^{\min(r,k-1)}\mathcal O_{\mathbf C_p},
$$

since 2 is a unit. The valuation of a generator is attainable. For $r<k$ these ideals agree. Only $r=k$ loses a factor of $p$, with weight $p^{-s_k}$. Tests omitting the final slot are identical. This proves sharpness for any such slot list. With $p=2$ this sign construction fails because 2 supplies the missing factor. That is a useful negative control.

More generally a final perturbation of depth $d$ times a unit, with $d$ a nonnegative integer, gives the output exponent $\min(r,d)$. The first difference therefore needs $d+1$ earlier slots when that many are available.

## Realizing the example with stable global data

For simplicity take consecutive slots $0,\ldots,k$, $E=\mathbf Q$, $L=I_2$, and order one on $p^i I$ with $I=[1,1+1/(2p^k))$. Elsewhere take order zero. Give $[0:1]$ weight $R(a)$ at 2 with the reversed coordinate basis. All other weights are zero. The flag carries half the total mass, is distinct from each mark, and the marks together carry the other half. This satisfies the paper's stability condition.

No prime other than $p$ links two frequencies here. A ratio at least one from intervals $i\le j$ lies strictly between $p^{j-i}/(1+1/(2p^k))$ and $p^{j-i}(1+1/(2p^k))$. The only possible integer is $p^{j-i}$. Thus every other prime sees isolated slots. At zero shift primitive integral rows have pivot zero. At 2 the unit second coefficient in the reversed basis gives the same isolated pivot for either sign. The mark heights, equality pattern and conjugation signs all agree, so the right side of Theorem 2.1 is common to both lists. The full left sides differ by exactly

$$
R(I)\,p^{-k}\log p=\frac{\log p}{p^k(2p^k+1)}.
$$

The comparison of proper subsets is local, with weights held fixed. We only use global stability for the two full lists. No claim of equality in the global inequality is needed.

## What was checked

- **Lean.** The [proof file](Contact.lean) proves the sum and diameter calculations given the per-layer comparisons. It proves interpolation, the product of kernels, the attainable last image and the two profiles for arbitrary commutative rings with the stated hypotheses, including an integral domain as the evaluation target. The countable family of evaluation maps in the statement may be extended to later slots. It also checks the minimum calculation. [The audit](Audit.lean) checks 11 declarations for the permitted axioms.
- **Written argument.** The application of those hypotheses to Fontaine's ring, the order argument, integration, signs and stable global data use the cited setup. We did not formalize the period ring or audit the full preprint. This is a workshop derivation with no priority claim.
- **Finite arithmetic.** The [checker](check.py) compares the integer formula, a gcd calculation, the overlap bounds and the even-prime control. No floating-point decision is needed.

From the repository root with the pinned dependencies available, run

~~~sh
python3 -B examples/spectral/check.py
mkdir -p .lake/build/lib/lean/examples/spectral
lake env lean -o .lake/build/lib/lean/examples/spectral/Contact.olean examples/spectral/Contact.lean
lake env lean examples/spectral/Audit.lean
~~~

## Two layers

[The next chapter](../../openai-math/spectral-height/README.md) answers the first question below for order two. Whole-slot panels can lose the entire four-contact budget. Keeping every proper layer profile reduces the sharp gap to one contact. [Try it](../../openai-math/spectral-height/index.html).

## Original questions

Does a sharper diameter than the pair budget hold when some slots have order greater than one? Which extra reading would recover the last sign without saving the full list of coordinates?
