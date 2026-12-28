# How many calls should the buyer budget?

[Back to the study](README.md) · [Pilot program](callbacks.py) · [Exact integer output](results/Callbacks.txt)

This note follows the paired result for one report. The aggregate counts and descent argument are separate work. The experiment considers each distinct pair of integer heights once. Traffic at a particular branch may have a different distribution.

## Count only the reports that could occur

Let B be an upper bound on the highest value. If a square root c ≥ 2 is fixed, each positive gap no larger than B/c² gives one different pair of heights. For triangular index d ≥ 1 each positive scale at most B/[d(d+1)] gives one pair. The triangular family includes constant packets.

The two heights recover the ratio and gap, so a pair cannot repeat within one family. It can appear once in each family. Such a report costs one additional bit. A conjectured counting recipe is therefore

    S(B) = sum over c≥2 of floor(B/c²)
    T(B) = sum over d≥1 of floor(B/[d(d+1)])
    A(B) = sum over shared roots c of floor(B/[2c²])

The sums stop when the next denominator exceeds B. There should be S+T−A distinct eligible reports and S+T−2A that settle the count immediately. Counting both routes as two customers would charge twice for one question.

| Highest allowed | Eligible pairs | Require a call |
| ---: | ---: | ---: |
| 71 | 91 | 0 |
| 72 | 97 | 1 |
| 512 | 775 | 7 |
| 2,450 | 3,859 | 35 |
| 83,232 | 134,894 | 1,190 |
| 1,000,000 | 1,627,729 | 14,308 |

The program compares the cumulative sums with all direct menus at each cap through 512. At eight selected caps through 10¹² it also checks the list of shared roots independently with an integer square test. Its last line is a recurrence prediction for a larger range.

## Does the recurrence omit anything?

Suppose 2c²=d(d+1) and c≥2. Try

    u = 3c − 2d − 1
    v = 3d − 4c + 1.

The identity (2d+1)²=8c²+1 gives 2d+1<3c and 3(2d+1)>8c. Thus u>0 and v≥0. Expansion gives 2u²=v(v+1), so v>0. Also u<c since d≥c. The case u=1 forces v=1. Applying the forward recurrence to (u,v) returns (c,d). Descent suggests that every admissible shared root lies on the sequence generated from (1,1), with that first trivial pair excluded.

**Next test.** Can the two proof systems check the descent and a finite invoice directly, including an impossibility certificate for one fewer call when the replies have to be collected separately? If a single combined question can cover several branches, the counting model changes.
