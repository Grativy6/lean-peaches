# Which changes can the record survive?

[One more power](README.md) · [Necessity](Shape.lean) · [Full classification](Transfer.lean) · [Arithmetic controls](PrimeTest.lean)

The [remainder record](README.md#two-integers-for-the-verdicts) says whether a finite list of natural numbers is empty, forces a particular remainder, or leaves several remainders possible. It answers this for every positive modulus.

Now apply the same function $f$ to every original number and ask for a remainder of the result. Can we answer from the record alone?

## A test with two tiny lists

The lists {1, 2} and {1, 2, 3} give the same record, base 0 and period 1. No modulus above 1 forces a remainder. After squaring, {1, 4} forces 1 modulo 3. The extra 9 in {1, 4, 9} makes that answer open. Any procedure receiving just the old record sees the same input twice.

These lists also show why an open remainder modulo 3 does not decide whether *any* original number was divisible by 3. In the first list none was. The second contains 3.

## Exactly which rules work?

For a function from natural numbers to natural numbers, the guarantee holds on **every finite list** exactly when at least one of the following holds.

1. $f(n)=an+b$ for nonnegative integers $a,b$.
2. $f(n+4)=f(n)$ for all $n$, and the steps $|f(n+1)-f(n)|$ all have the same size.

A constant fits both. The sequence 0, 1, 2, 1 repeated fits the second. The step back to the start of a repeating block counts.

### Why the list is this short

Every pair $n,n+1$ has the same record. Its transformed period is the absolute difference of the outputs. That forces all adjacent steps to have one size.

If a step reverses, the outputs two places apart agree. Every pair $n,n+2$ starting in that same parity has the same input record. So the reversal occurs at every such pair. On the other parity there are at most two possible output heights, one step above or below the common value. The absolute differences two places apart must also be constant on this parity. The other heights either stay put or alternate. In both cases the pattern repeats after four places.

Without a reversal, a downward step would force downward steps forever. Nonnegative outputs rule that out. What remains is a straight line.

### Why both rules suffice

For $an+b$ modulo $m$, equality of outputs reduces to equality of inputs modulo $m/\gcd(m,a)$. The record answers that question already.

For the repeating pattern, if $m$ divides the common step size then all outputs agree modulo $m$. Otherwise opposite parities cannot give equal remainders. Within one parity there are only two input classes modulo 4. The input record says whether all the values have a single parity and whether they have a single remainder modulo 4. That is enough to settle agreement and the value when determined.

## Calculating with a record

For a nonempty record with base $a$ and period $g$, the list $[a,a+g]$ has that same record. Apply a safe transformation to these two arithmetic representatives and summarize their outputs. [PrimeTest.transform](PrimeTest.lean) proves this procedure. With period zero the two representatives coincide. Neither representative is evidence that a particular source occurred.

The classification is universal for this record and natural-valued functions. On a particular restricted board some other rules can work, but their validity needs a separate argument.
