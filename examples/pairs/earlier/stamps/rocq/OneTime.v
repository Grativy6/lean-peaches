From Stdlib Require Import Arith Lia.
Require Import StrictOrder RankBand FixedLinks ClockOrder.

Definition oneTime n:Clock n.
Proof. refine({|times:=fun _=>0|});intros;lia. Defined.
Definition allEarly n:=endpoint(oneTime n)(oneTime n)0.
Definition allLate n:=endpoint(oneTime n)(oneTime n)1.
Definition blockwise n k:=Possible(allEarly n)k \/ Possible(allLate n)k.
Definition freely n k:=attainable(oneTime n)(oneTime n)k.

Theorem ranks n i:rank(allEarly n)i=0 /\ rank(allLate n)i=n.
Proof.
 change(total n(fun _=>0)=0 /\ total n(fun _=>1)=n).
 induction n as[|n ih];cbn[total];lia.
Qed.
Theorem onlyEarly n k:Possible(allEarly n)k<->k=n.
Proof.
 rewrite possible_iff,pointwise. split.
 - intros[le h];destruct(Nat.lt_ge_cases k n)as[lt|ge];[|lia].
   specialize(h k lt);rewrite(proj1(ranks n k))in h;lia.
 - intro eq;split;[lia|]. intros i hi;rewrite(proj1(ranks n i));lia.
Qed.
Theorem onlyLate n k:Possible(allLate n)k<->k=0.
Proof.
 rewrite possible_iff,pointwise. split.
 - intros[le h];destruct(Nat.lt_ge_cases 0 n)as[lt|ge];[|lia].
   specialize(h 0 lt);rewrite(proj2(ranks n 0))in h;lia.
 - intro eq;split;[lia|]. intros i hi;rewrite(proj2(ranks n i));lia.
Qed.
Theorem bucket n k:freely n k<->k<=n.
Proof.
 unfold freely;rewrite clockRange.
 change(band(allEarly n)(allLate n)k <-> k<=n).
 split;[intros[le _];assumption|]. intro le;split;[lia|].
 intros i hi;rewrite(proj1(ranks n i)),(proj2(ranks n i));lia.
Qed.
Theorem blocks n k:blockwise n k<->k=n \/ k=0.
Proof. unfold blockwise;rewrite onlyEarly,onlyLate;tauto. Qed.
Theorem test:freely 2 1 /\ ~blockwise 2 1.
Proof. rewrite bucket,blocks;lia. Qed.
