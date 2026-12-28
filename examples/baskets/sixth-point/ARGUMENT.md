# Can the sixth point ruin everything?

[Choose the positions](index.html) · [Result](README.md) · [Proof map](MAP.md)

We allow any nonzero polynomial

~~~text
Q(x,y) = ax² + bxy + cy² + dx + ey + f.
~~~

A fit means Q vanishes on all the selected points. We allow singular conics, including pairs of lines, and also polynomials of lower degree.

## Five always fit

Label the five points A,B,C,D,E, allowing coincidences. Let L(P,Q) be a nonconstant affine linear function vanishing at P and Q. For a vertical pair or repeated point use the vertical line.

If L(A,C) vanishes at B, multiply it by L(D,E). If L(B,D) vanishes at A, use it with L(C,E). In either case the product is nonzero and vanishes at all five.

Otherwise set

~~~text
F = L(A,B) L(C,D)
G = L(A,C) L(B,D).
~~~

Both vanish at the first four points. If F(E)=0 we are done. Otherwise G − G(E)F/F(E) vanishes at all five. It is nonzero because at the midpoint of A and B, F is zero while G is nonzero. Both factors of G there are half of values already known to be nonzero.

## The six probes

Inside a region containing an open square, choose a center P and a positive step h small enough that the following six points are strictly inside.

~~~text
P     P+(h,0)     P−(h,0)     P+(0,h)     P−(0,h)     P+(h,h)
~~~

The horizontal and vertical second differences are 2h²a and 2h²c. The diagonal mixed difference is h²b. If all six values vanish, first the three quadratic coefficients vanish. The two first differences then give d=e=0, and the center gives f=0.

Consequently any nonzero quadratic has a nonzero value on at least one of these probes. This works no matter how small h is. The signed cancellation identities are checked in a commutative ring. The nonzero step and the real-number operations enter separately.

## Exchange one point at a time

Keep a list of six points with both properties below.

1. Any six prescribed values can be interpolated by some quadratic.
2. Only the zero polynomial vanishes at all six points.

The six probes at the origin with h=1 have both properties. The formal files give the interpolation formula.

Let P be the first point in the list. Find the polynomial W whose value is one at P and zero at the remaining five. At least one probe Z of the next box has W(Z) ≠ 0. Replace P by Z.

For any desired values at the new six points, first interpolate a polynomial Q with the right values at the five retained positions. To impose the requested value a at Z, take

~~~text
Q + ((a − Q(Z)) / W(Z)) W.
~~~

This keeps all five retained values. To see uniqueness, suppose Q vanishes on the replacement list. Then Q − Q(P)W vanishes on the original list and hence everywhere. Evaluate at Z. Since W(Z) is nonzero, Q(P)=0. Thus Q vanished at all the original positions, too.

Move the replacement to the back of the list and repeat. After six exchanges one point lies in each requested box. Only the zero polynomial can vanish on all six.

## Exact finite examples

The independent readers evaluate rows (x², xy, y², x, y, 1). A selection breaks every fit precisely when its rank is six.

| Layout | Ordered selections of rank six |
| --- | ---: |
| Parabola | 46,430 |
| Circle | 46,076 |
| Row | 20,430 |
| One box | 720 |

Each layout has 6⁶ = 46,656 ordered selections. In the last one, a repeated position gives a repeated row. Every successful selection therefore uses all six distinct probes, in some order. Conversely every permutation works by the six-probe argument. That gives 6! = 720.

These counts are computed examples. The general paired theorem establishes the existence of a successful selection in any six regions with interior. The connection with the moving bend is the order of the quantifiers. A candidate curve can select compatible points. An independent adversary can instead select a tuple for which there is no candidate.
