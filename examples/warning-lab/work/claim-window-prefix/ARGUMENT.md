# One row, one exponent, many tests

[Reader](index.html) · [Overview](README.md) · [Source map](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The model uses fixed-width names for labeled subsets and a single shared overflow warning. We use \(M_s=\operatorname{lcm}(1,\ldots,s)\), \(S_k(n)=\sum_{j=0}^k\binom nj\), and \(A=\{0,\ldots,16,32\}\).

## 1. The common row is a theorem

Fix \(k\ge2\), an exponent b and a prime cutoff Q. For \(k<q\le Q\) prime, each lower binomial index is smaller than q. Lucas’s identity gives \(S_k(n)\equiv S_k(n\bmod q)\pmod q\). This is the inherited `Window.Inside.row_digit`.

Suppose each q has **some** row yielding \(2^b\bmod q\). Choose one such row per q. Distinct primes are coprime, so the Chinese remainder theorem combines the choices into a single n. The same calculation allows another free condition modulo any number coprime to the product of the primes. Every multiple of the combined period gives a further solution by addition.

In particular choose \(n\equiv0\pmod{2^k}\). All tested primes are odd. The earlier translation identity `Odd.ways_shift` gives \(S_k(n)\equiv S_k(0)=1\pmod 2\). Choose n beyond the desired bound and \(2^b\). Since \(S_k(n)\ge n+1\), this count is odd, larger than the claimed power and not a power of two at all.

This proves [common_row](RowAssembly.lean) in both directions. Fixing a row in each column yields one common false row. It has no promise about binary length. Section 5 gives that separate promise.

## 2. The common exponent needs its own argument

Call a label a reachable remainder modulo m if a single pair n,b passes the prime tests and \(b\bmod m=a\). Take a prime f, a positive period m, a label \(r<m\) with a known exact row \(S_k(x)=2^r\), and a copy \(i<f\). We want \(a=r+mi\) modulo \(mf\).

Separate the tested primes by whether \(f\mid q-1\). For this theorem assume every q with that property satisfies \(2^{mf}\equiv1\pmod q\). Then a is reachable **if and only if** each such q individually admits \(2^a\) as a count residue.

Necessity follows from the exponent period. For sufficiency, let D be the product of \(q-1\) over the other primes. Since f is prime, \(\gcd(D,f)=1\). Choose arbitrarily large t with

$$ t\equiv i\pmod f,\qquad t\equiv0\pmod D. $$

Then \(b=r+mt\) has the required remainder. For the primes in the first group we can use the indicated witnesses. At every other prime Fermat’s theorem makes the original row x work. Section 1 supplies one common row beyond any prescribed cutoff. This gives [slots_iff](PrimeStep.lean). A separate period argument in [later_copy](AllNineteen.lean) shows that every reachable label repeats arbitrarily late on false records.

## 3. The exact prime cutoff for sixteen swaps

An actual power yields a valid pair for every Q. In the other direction we only infer its exponent label. The exact rows at n = 0 through 16 and n = 33 supply all eighteen original labels. Only the last of those rows needs an overflow warning.

The previous study allowed all primes on a chosen exponent period. A prefix of primes does not automatically supply that hypothesis. [Bounded](Bounded.lean) checks each actual table’s q against Q. [StartingPoint](StartingPoint.lean) uses the 100 earlier meters through \(M_{32}\), then 159 of the 171 later panels through \(M_{96}\). All are at most 12,497. The input is now a genuine finite prefix.

At each step from m to \(mf\), test all \(18(f-1)\) nonzero copies. For a panel q, validate a period d dividing \(mf\) and an image containing every row residue through \(q-1\). A missing bit eliminates the entire candidate. The new tables bound the lower 16 Pascal columns using slots of 225 bits. Every table prime is below \(2^{15}\). The counting recurrence and the overflow bound come from the previous study.

| f | Prefix just before the step’s own decisive test | Individually relevant primes below it | Old label r | Copy i | Next prime | Required, missing residue |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 97 | 12,610 | 15 | 12 | 56 | 12,611 | 771 |
| 101 | 11,716 | 16 | 5 | 79 | 11,717 | 8,657 |
| 103 | 15,450 | 18 | 9 | 17 | 15,451 | 9,184 |
| 107 | 17,976 | 18 | 15 | 56 | 17,977 | 2,435 |

The table grants the preceding restriction in each row. The [lower certificates](NearMisses.lean) verify every relevant prime. For each index in the short progression \(q=fi+1\), Lean requires an entry, a value below two or a proper factor. Section 2 turns the table witnesses into common false records. [FourCutoffs](FourCutoffs.lean) excludes every competing extra label, then the last one.

**The surprise at 101.** The 97 step costs 12,611, more than 11,717. If the earlier restriction is missing, the single remaining wrong label at 97 can take 101 possible positions. With the tests through 12,610, exactly copy 14 survives. It must actually occur because the 97 witness passes those same tests and needs some position. Its value is

    1016336191492922089800523771490016466281612

and reducing this modulo \(M_{101}/97\) gives 12. A test through 12,611 resolves the older obstruction and the 101 step then follows. This is [list101](AllNineteen.lean). The plateau theorem checks the LCM endpoints through 108. No assumption about the outcome of a later test is needed before charging it.

## 4. A 4,201-bit count

At \(k=16,b=4200\), the product of all primes from 17 through 79 is 107147677900122307955347471. The distinguished row in [Seventeenth](Seventeenth.lean) passes them all. The first unexpected 1 is at position 91 after the leading 1 and position 85 from the right, counting each from one. Thus for d trailing digits and \(166-d\) digits after the leading 1, both readings match exactly when \(76\le d\le84\).

At q = 83 the required residue is 30. Lean reduces all 83 rows and finds no 30. The distinguished row gives 49. The [numerical reader](survey.py) also builds a witness for each split by combining one row per prime with a binary ending, then moving onto that progression just beyond the power. Its low-bit search is checked afterwards at every split by recomputing the entire count. The general proof of existence uses the next argument.

## 5. Matching the true length

Take the product U of the finite prime bank. It is odd. Matching every prime separately on a common row is equivalent to matching modulo U. With d trailing zeros this is a single test modulo \(2^d U\). [Ends](Ends.lean) proves that equivalence and applies the earlier `Window.Growing.low_budget` theorem.

Specifically, once \(W+C\le\lfloor b/k\rfloor\), where C is the explicit `charge k U`, feasibility is equivalent to the following statement. For every split \(L+d\le W\), some row n has

* \(n>k\), \(2^b<S_k(n)<2^{b+1}\), and no extra warning bit,
* \(\lfloor S_k(n)/2^{b-L}\rfloor=2^L\),
* \(S_k(n)\equiv2^b\pmod {2^d}\) and all requested prime congruences.

The row may change with the split. Each row individually passes all its checks. The earlier crossing argument locates a row just above the target power within a progression preserving the low readings. At 4,200 the charge is 96, leaving \(262-96=166\) digits.

A reachable label modulo m has some exponent b. Adding any multiple of \(m\varphi(U)\) preserves the label and the power residue. Start sufficiently far along that progression to pay C. Thus the budget \(\max(0,\lfloor ab/h\rfloor-C)\) works at every exponent on the resulting progression when \(ak\le h\). The rate is rational, h is positive, and one fixed deduction covers the entire progression. This is the forward construction in [rate_law](RateLaw.lean).

## 6. Above the boundary

For \(ak>h\) write \(W(b)=\max(0,\lfloor ab/h\rfloor-c)\) with any fixed nonnegative c. Define

* \(d_0=0\) for even k, and \(d_0=\lfloor k/2\rfloor\) for odd k,
* \(s=1\) for even k, and \(s=1+\lfloor\log_2 k\rfloor+\lfloor k/2\rfloor\) for odd k,
* \(T=\mathrm{beginAt}(k,0)+h(\mathrm{Cost}(k,0)+c)\), using the explicit constants from the earlier leading-digit study,
* \(D=\lceil h/(ak-h)\rceil\) and \(z(b)=\lfloor b/k\rfloor-T\).

Use the split that saves up to \(d_0\) low bits and spends the rest after the leading 1, capped at the available length. It is a necessary test for passing every split. Real hits pass it too.

Take two passing exponents b and \(b+kg\), with \(g\ge s\). If \(z(b)\ge Dg\), then both readings pay for the high-precision comparison in `Window.Growing.forbidden_pair`. Its two row centers would have to align by an exact factor of \(2^g\). For even k the earlier parity condition forbids this. For odd k it contradicts the low bits. So [spaced](Spacing.lean) proves \(z(b)<Dg\).

For \(J\le z(b)<2J\) with positive J, assign b two coordinates

$$ b\bmod(ks),\qquad \left\lfloor Dz(b)/J\right\rfloor. $$

If two distinct exponents had the same coordinates, their difference would be \(kg\) with \(g\ge s\), but \(Dg<J\). That contradicts the spacing inequality. There are \(ksD\) pairs of coordinates. [FewPerBand](FewPerBand.lean) therefore bounds the number of passing exponents in \(J\le z<2^tJ\) by \(tksD\).

Any infinite arithmetic progression has pairs a fixed \(kg\) apart arbitrarily late. This gives the reverse implication in `rate_law`. At k = 16, rate 1/15 and c = 0, T = 201, s = 1, D = 15, so the bound is 240 per doubling. It is a bound on distinct exponents. It does not count rows or promise 240 examples.

## 7. Actual hits

Write \(M=M_{107}\). A hit beyond row 33 must have \(b>32\), by strict increase, and \(b\bmod M\in A\), hence \(b\ge M\). The period multiplier over \(M_{100}\) is \(101\cdot103\cdot107=1113121\).

For these rows \(16!S_{16}(n)\le17n^{16}\) and \(17\cdot5^{16}<16!\). Thus \(n>5\cdot2^{M/16}\). The binary length of n is at least \(M/16+3\). [RunBound](RunBound.lean) restates this directly for the original warning predicate.

For genuine hits take rate 1 and no deduction. At sixteen swaps T = 47 and D = 1. Let \(u=\lfloor b/M\rfloor\). Since the remainder is at most 32, \(\lfloor b/16\rfloor\) lies between \(uM/16\) and \(uM/16+2\). Two increasing exponents in one class modulo 16 must have \(z(b_2)>2z(b_1)\). If \(u_2<2u_1\), the gap of a full \(M/16\) contradicts that inequality. Consequently \(u_2\ge2u_1\). Each positive lap interval \([J,2J)\) has at most one genuine hit per class. Strict monotonicity makes this a bound of sixteen on actual run counts.

## Unresolved

These arguments give spacing, necessary labels and exact observation prices. The last hit at sixteen swaps has not been located. Extending a finite prefix alone cannot decide every possibility.
