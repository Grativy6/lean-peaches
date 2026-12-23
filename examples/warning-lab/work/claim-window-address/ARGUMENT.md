# Row recovery from the fitted square

[Guide](README.md) · [Proof map](MAP.md)

## 1. Read just above the common ending

Write $k=2m$, $x=2n-k+3$ and $S_k(n)=\sum_{i=0}^k\binom ni$. Use the integer square fit H of the centered polynomial $P_k(x)=2^k k!S_k(n)$, with its original scale $D=4^m$. The polynomial $D^2P_k-H^2$ has degree less than m. Set $F(n)=H(2n-k+3)$.

In our three applications the exact common orders t of F at two are 30, 11 and 27. Thus every F ends in a one followed by t zeros. Even for negative values the congruence uses the same Euclidean remainder. Read

$$w_L(n)=\frac{F(n)-2^t}{2^{t+1}}\pmod {2^L}.$$

The target of a B-bit recovery is $n\bmod 2^B$. The count check at depth d is $2^d\mid S_k(n)$. Assume all sufficiently late rows passing the check remain possible. The cutoff is arbitrary and public.

## 2. How many branches are there?

Separate the rows as $n=b+2^a u$ with $0\le b<2^a$. The three cases use a = 3, 0 and 1. On a fixed branch,

$$w_L(b+2^a u)=w_L(b+2^a v)\quad\Longleftrightarrow\quad u\equiv v\pmod {2^L}.$$

For odd m this follows in general from the earlier coefficient proof. The polynomial $m!H/D$ has integral coefficients and is congruent to X coefficient by coefficient modulo two. Subtracting its values at x and y produces $(x-y)$ times an odd integer. The odd part of $m!$ cancels from the divisibility test. Restore the one additional factor two from the shift. This proves the displayed equivalence with a = 0 and $t=2m-v_2(m!)$.

At 16 and 20 we instead check the translated coefficients on each branch. After removing its constant, $F(b+2^a u)$ has linear coefficient $2^{t+1}$ times an odd number. Every higher coefficient is divisible by $2^{t+2}$. The same subtraction works.

Consequently the pair consisting of the branch and the L digits is a bijection on the $2^{a+L}$ addresses. Each possible reading occurs once on every branch. Exactly a additional bits suffice and are necessary for arbitrary rows. To decode, start with b. At each step compare the lower candidate with the next observed digit. Either keep it or add the next power of two.

## 3. Paying with divisibility

In all three cases $16\le k<32$. The period of the count modulo $2^d$ is $2^{4+d}$. This comes from the earlier checked Pascal-column argument. To learn the branch, it is enough that equal short readings on the survivors of a complete period always give the same b. At 16, the entire period at d = 7 supplies 16 distinct eight-bit readings. At 20, d = 6 leaves 64 addresses but only 24 different seven-bit readings. All addresses giving the same reading agree in parity.

The converse is stronger than a finite table failure. At 20 the two representatives 13 and 404 both pass d = 5. They differ in parity but have the same eight-bit reading, 61. Those eight digits and the branch cover a full nine-bit period. Because the map on each branch is bijective at **every** precision, both representatives can be continued to the same longer reading. The divisibility condition survives. Translating by a large common multiple of the periods takes the pair beyond any chosen starting row. At 16, use 8 and 10 at d = 6 and L = 7.

So a weak count check can defeat arbitrarily many additional digits. To see why additional count precision cannot repair too short a reading either, we must keep two different addresses alive through arbitrary depths.

## 4. Propagating addresses

For $p=2^{4+s}$ let $\Delta=S_k(r+p)-S_k(r)$. The earlier two-sample identity says

$$S_k(r+pu)\equiv S_k(r)+u\Delta\pmod {2^{2s+2}}.$$

Suppose the starting value is divisible by $2^{s+e}$ and the slope has order exactly s + e. For $e\le s$ one of r and r + p passes the next depth. On the doubled progression the new slope has order exactly s + e + 1. Iteration preserves the old address while improving divisibility as far as desired. This supplies the lower-bound collisions, even if all early rows have been discarded.

For the other direction, a slope of order **at most** s + e suffices to force the next address bit. Given two rows on this progression that both pass depth s + e + 1, their offsets must differ by an even number. Otherwise the difference would retain the slope's nonzero digit. If $e\le s$, the required bound persists at all later levels. At $e=s+1$ we check one further level before using the induction.

| k | First s | Maximum excess e | Initial address bits | Subsequent guaranteed depth |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 0 | 0 | 4 | d + 4 |
| 18 | 5 | 6 | 9 | d − 2 |
| 20 | 4 | 5 | 8 | d − 1 |

In each case the calculation uses legal counts at finitely many small inputs. If the slope vanishes too deeply at a later row, the two-sample identity brings both that excessive vanishing and the required count divisibility back to the checked period.

The decoder tests at most $2^{e+1}$ offsets per step using the two starting counts. Some offset must work because the supplied row exists. All passing offsets agree in the next bit. When an address is already known to more places than this procedure would give, retain the longer address.

For sharpness, use a progression having the maximum excess at the desired depth. Its starting point and its next point both pass, share the recovered bits and differ at the very next one. The proof allows any lower cutoff on the two rows.

## 5. The shorter readings

At 18 swaps the ninth observed digit can be replaced by a count check. For each of the 512 nine-bit addresses, test whether $\gcd(2^{11},\Delta)$ divides the starting count. This is necessary by the two-sample identity. Just 18 addresses survive. Eight observed digits separate them. Five already identify seven low row bits. The two surviving branches starting at 37 and 933 prevent the eighth row bit from being recovered with just seven observed digits. The [three exact curves](Stairs.lean) include all shorter readings and all later depths in their stated ranges.

An eighth or seventh digit can appear to buy many more bits at once. The extra information was already supplied by the count promise. Before the distinguishing digit, two entire branches could pass. After it, only one survives.

## 6. What can this tell us about genuine warning hits?

Only the additional hits, other than the known halfway row, are in this claim. An initial checked scan below $2^{160}$ covers the region before the square fit is accurate enough. If $S_k(n)=2^b$ at any later hit, put

$$Y=\left\lfloor\sqrt{D^2 2^k k!\,2^b}\right\rfloor.$$

The previous floor rule gives F equal to Y or Y + 1. The known low ending means $\lfloor Y/2^{t+1}\rfloor$ is exactly the value to read. This extracts the required L digits using only b and the constants for this allowance. Each proposed b now supplies one candidate by the decoder. A final count test is indispensable. Strict monotonicity alone also gives at most one row per exponent. The new feature is how this candidate can be recovered from local digits at successively greater precision.

The [reduced-depth version](FastDepth.lean) needs far fewer than b count-zero steps. If n contains k disjoint blocks of size u, taking one item per block gives at least $u^k$ subsets. Hence $n<2^{\lfloor b/k\rfloor+6}$ for these three k. Use d equal to $\lfloor b/k\rfloor$ plus 2, 8 or 7 respectively, increased to 7, 11 or 9 when necessary. This bounds the number of decoder steps. It is not a bound on the full bit complexity of extracting Y or testing the row.

Exactly k short readings remain possible in the three respective cases for d ≥ 7, 11 and 7. A finite catalogue supplies one indefinitely liftable witness for each word. The smaller-period tables exclude all other words. Thus the reading can be stored using four bits at 16 and five at 18 or 20. The lower bounds concern rows passing the count promise.

For two additional hits $n<r$ with the same short reading, the larger passes the smaller's depth b. The addresses must agree to b + 4, b − 2 or b − 1 bits. Thus their gap is at least $16 S_{16}(n)$, $S_{18}(n)/4$ or $S_{20}(n)/2$. The [block bound](SameWord.lean) allows at most k additional hits in the corresponding interval starting at any row, using integer floors for its width.

## Unresolved

Even an arbitrarily high finite divisibility check permits false positives. The constructions can change the witness each time the depth increases. Neither a single extra hit nor a proof of all-row uniqueness is supplied by the address theorem.
