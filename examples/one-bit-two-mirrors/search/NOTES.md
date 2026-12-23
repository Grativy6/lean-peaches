# Numerical check of the distance to any one-break coloring

From this directory in a separate Python environment, run `python3 -m pip install python-sat==1.9.dev27` and then `python3 Radius.py 15`.

The script checks the 545-entry baseline by direct enumeration. It then seeks six colors for 274 representatives. All ordinary reflection pairs collapse to their smaller representative, with 273 as the fixed point. Positions 182 and 364 take separate variables. Collapsing all 74,256 sum triples and discarding redundant constraints gives 273 unequal-color pairs and 24,572 triples that must avoid a common color.

The folded constraints are invariant under interchanging the variables for 182 and 364. The script verifies this directly before sorting their colors. Both of these positions and the pair 207,339 are exempt from the cost. Every other lower representative, including 273, costs one when changed. RC2 accumulates a lower bound on this cost from inconsistent subsets of the preferences for unchanged colors. It stops when that bound reaches the requested target. This computation uses the solver's verdict and does not produce a Lean proof.

A lower bound of k implies at least 2k changed positions in the full word. Among k changed ordinary representatives at most one is the center, so at least 2k−1 positions change there. At least one more must change to make 207 and 339 agree. This also holds after any global relabeling, since a relabeled possible answer still satisfies all the same Schur and reflection constraints.

The result places a lower bound on distance. It need not be attained and it does not settle global existence.

## Preserving three piles

Run `python3 ThreePiles.py` in this directory with CaDiCaL 2.1.2 on PATH. Alternatively set the CADICAL environment variable to the executable path. The script fixes all ordinary representatives of each selected triple of piles, leaving the two originally mismatched pairs entirely free. Every triple failed. The solver result rules out keeping three original piles intact outside those four positions, even allowing new members. Cases with only two preserved piles remain unresolved here.
