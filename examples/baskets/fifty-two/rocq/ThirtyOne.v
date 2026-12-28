From Stdlib Require Import ZArith Reals Lra Lia NArith List Bool.
Require Import ClockAlgebra ClockRank Crossings ImageForm FourSigns ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents BowForm Cap BandTable SwapY FourRivals TileChoice AllFour FineWindows OneAway Survival ExactCell FarSide Landmarks Layouts FieldTest Winners EllipseTest Escapes EscapesII EscapesIII EscapesIV FiftyTwo HardCases.
Import ListNotations.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation Q := (Quad R).
Local Abbreviation mkQ := (ClockAlgebra.mkQ R).
Local Abbreviation qa := (ClockAlgebra.qa R).
Local Abbreviation qb := (ClockAlgebra.qb R).
Local Abbreviation qc := (ClockAlgebra.qc R).
Local Abbreviation val := (ClockAlgebra.val R Rplus Rmult).
Local Abbreviation cast := IZR.

Local Abbreviation perp := (ImageForm.perp R Rmult Rminus).
Local Abbreviation volume := (ImageForm.volume R Rplus Rmult Rminus).
Local Abbreviation area := (ImageForm.area R Rplus Rmult Rminus).
Local Abbreviation slopeGap := (ImageForm.slopeGap R Rplus Rmult Rminus).



Definition Explains (m:N) (r:HardCases.Path) := Rival m (fst r) (fst (snd r)) (snd (snd r)).
Definition Serves (test:N->HardCases.Path->Prop) (pool:list HardCases.Path) :=
  forall m,In m designs -> ~Wins m -> exists r,In r pool /\ test m r.

Theorem link_law (m:N) (r:HardCases.Path) (e:Explains m r) : Spoils m r.
Proof.
  destruct e as [leg [[_ v] [i j]]]. split. exact leg. split.
  - intros [_ f]. lra.
  - right. exists 15. exact (conj i j).
Qed.

Theorem assemble_law (l:list N) (each:forall m,In m l->Defeat m) :
    exists pool:list HardCases.Path, length pool=length l /\
      forall m,In m l -> exists r,In r pool /\ Explains m r.
Proof.
  induction l as [|a l ih].
  - exists []. split. reflexivity. intros m h. contradiction.
  - destruct (each a (or_introl eq_refl)) as [p [q [d h]]].
    destruct (ih (fun m hm=>each m (or_intror hm))) as [rs [sz cov]].
    exists ((p,(q,d))::rs). split. cbn. rewrite sz. reflexivity.
    intros m [e|t].
    + subst m. exists (p,(q,d)). split. left. reflexivity. exact h.
    + destruct (cov _ t) as [r [mem b]]. exists r. exact (conj (or_intror mem) b).
Qed.

Theorem supply_law : exists pool:list HardCases.Path, length pool=31%nat /\ Serves Explains pool.
Proof.
  destruct (assemble_law maximal negatives_law) as [pool [g f]].
  exists pool. split. exact (eq_trans g (proj1 (proj2 (proj2 (proj2 table_law))))).
  intros m h no.
  pose proof (proj1 (proj1 (proj2 (entire_law m (proj1 (proj1 (sample_law m) h))))) no) as left.
  unfold covered in left. apply existsb_exists in left. destruct left as [s [i j]].
  destruct (f _ i) as [r [member e]].
  exists r. split. exact member. exact (less_law _ _ j _ _ _ e).
Qed.

Theorem charge_law (ms:list N) (u:NoDup ms) (incl:forall m,In m ms -> In m privateRows)
    (pool:list HardCases.Path) (cov:forall m,In m ms -> exists r,In r pool /\ Spoils m r) :
    (length ms<=length pool)%nat.
Proof.
  revert pool cov. induction ms as [|x xs ih];intros pool cov.
  - cbn. lia.
  - inversion u as [|? ? sep ok];subst.
    destruct (cov x (or_introl eq_refl)) as [r [mem bad]].
    destruct (in_split _ _ mem) as [l [k e]]. subst pool.
    assert (step:forall m,In m xs->exists t,In t (List.app l k) /\ Spoils m t).
    { intros m hm. assert (inc:In m (x::xs)) by (right;exact hm).
      destruct (cov _ inc) as [t [v h]].
      exists t. split;[|exact h]. apply in_app_iff in v. apply in_app_iff.
      destruct v as [a|[p|g]].
      - left. exact a.
      - subst t.
        pose proof (HardCases.distinct_law x m (incl _ (or_introl eq_refl)) (incl _ inc) r bad h) as z.
        exfalso. apply sep. rewrite z. exact hm.
      - right. exact g. }
    pose proof (ih ok (fun m h=>incl m (or_intror h)) (List.app l k) step) as n.
    rewrite !length_app in *. cbn [length] in *. lia.
Qed.

Theorem minimum_law :
    (exists pool:list HardCases.Path,length pool=31%nat /\ Serves Explains pool /\ Serves Spoils pool) /\
    forall pool,Serves Spoils pool -> (31<=length pool)%nat.
Proof.
  split.
  - destruct supply_law as [s [n h]]. exists s. split. exact n. split. exact h.
    intros m i k. destruct (h m i k) as [r [t e]]. exists r. exact (conj t (link_law _ _ e)).
  - intros pool service.
    destruct table_law as [_ [_ [_ [_ [_ [len nodup]]]]]]. rewrite <-len.
    apply (charge_law privateRows nodup (fun _ h=>h) pool).
    intros m hm. exact (service m (proj1 (hard_law m hm)) (proj1 (proj2 (hard_law m hm)))).
Qed.
