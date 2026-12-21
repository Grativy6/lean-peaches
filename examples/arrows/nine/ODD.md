# Even an odd reading fails

[Main sign lemma](PROOF.md) · [Finite residue calculation](odd.py) · [Result](odds.log)

Here is a separate strengthening of §2. No rational-linear functional on $K^3$ can give **odd integers** on all D, I and C radii at the common scale when their frames are over K. The final lower bound uses only the simpler sign version.

In each frame let $v$ represent the trace functional and put $x=\operatorname{Tr}(v)$, $y=\operatorname{Tr}(\phi v)$ coordinatewise, $z=2y-x$. Thus

$$
 20\|v\|^2=A+B\sqrt5,\qquad A=5\|x\|^2+\|z\|^2,\quad B=2x\cdot z .
$$

These two rational coefficients are invariant under orthogonal changes of frame over K.

In the D frame the box and rectangle sign flips make $x,y$ integral, since the difference of two odd readings is even. The box gives odd $\sum x_i$ and each rectangle gives odd $y_j-x_j+y_{j+1}$ cyclically. In the I frame the same sign flips make $x$ and $y-x$ integral and give odd $y_j-x_j+x_{j+1}$.

Reducing $x,y$ modulo four determines $A,B$ modulo sixteen. To see this, expand in $x,y$ as $A=6\|x\|^2-4x\cdot y+4\|y\|^2$, $B=4x\cdot y-2\|x\|^2$. The intersection of the two finite lists is $(2,6)$ or $(10,14)$ modulo sixteen.

In the C frame apply the box test to $pv$. Its two invariants are $(3A-5B)/2$ and $(3B-A)/2$, necessarily $(4,0)$ modulo eight. Its new $x$ is integral with odd sum. The new $z$ is rational and its squared length is an integer. Its common denominator in lowest terms must be odd. Otherwise three squares would sum to zero modulo four with at least one odd numerator, which is impossible. Thus $z$ has residues modulo four and the invariants modulo eight follow from these residues and those of $x$. No such pair gives $(4,0)$, even allowing $z$ to range freely. Both finite loops use only $4^6$ inputs each.
