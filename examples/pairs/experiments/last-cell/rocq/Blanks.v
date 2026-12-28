From Stdlib Require Import Arith Bool Lia.
Require Import Fault Panels.

Fixpoint Mixed (g:Panel) (f:Label) (n e:nat) (p:Pool) : Prop :=
 match n with
 | O => forall x y,p x 0 -> p y 0 -> f x=f y
 | S m => exists q,legal g q /\ (forall b,Mixed g f m e (see p q b)) /\
                      (forall j,e=S j -> Mixed g f m j p)
 end.
Definition Down (p:Pool) := forall s i j,i<=j->p s j->p s i.
Lemma downSee p (d:Down p) q b : Down (see p q b).
Proof. intros s i j h. apply d. lia. Qed.

Lemma addTime g f n m p (d:Down p) (w:Win g f n p) (more:n<=m) : Win g f m p.
Proof.
 induction more;[exact w|].
 exists (g 0). split;[apply ordinary|].
 intro b. eapply sub;[|eassumption]. intros s k h. unfold see in h. eapply d;[|eassumption]. lia.
Qed.

Lemma quiet g f p (d:Down p) (w:Win g f 0 p) n e : Mixed g f n e p.
Proof.
 revert p d w e. induction n;intros p d w e;[exact w|].
 exists (g 0). split;[apply ordinary|]. split.
 - intro b. apply IHn;[apply downSee;auto|]. eapply sub;[|exact w].
   intros s k h. unfold see in h. eapply d;[|eassumption]. lia.
 - intros j _. now apply IHn.
Qed.

Lemma retry g f n e k p (d:Down p) (w:Win g f k p)
    (budget:k+e<=n) : Mixed g f n e p.
Proof.
 revert p d k w e budget. induction n;intros p d k w e budget.
 - assert(k=0)by lia. subst. exact w.
 - destruct k as [|k].
   + apply quiet;auto.
   + destruct w as [q [hq r]]. exists q. split;auto. split.
     * intro b. eapply IHn;[apply downSee;auto|exact (r b)|lia].
     * intros j hj. apply (IHn p d (S k));[exists q;auto|lia].
Qed.

Lemma strip g f n e p (w:Mixed g f n e p) : Win g f (n-e) p.
Proof.
 revert p e w. induction n;intros p e w;[exact w|].
 destruct w as [q [hq [r blank]]]. destruct e as [|e].
 - exists q. split;[exact hq|]. intro b. replace n with (n-0) at 1 by lia. apply IHn. apply r.
 - exact (IHn p e (blank e eq_refl)).
Qed.

Lemma exactFee g f valid t e n d
    (yes:Win g f (S d) (start valid t)) (no:~Win g f d (start valid t)) :
    Mixed g f n e (start valid t) <-> S d+e<=n.
Proof.
 assert(down:Down (start valid t)).
 { intros s i j h [a b]. split;auto;lia. }
 split.
 - intro ok. destruct (le_lt_dec (n-e) d);[exfalso|lia].
   apply no. exact (addTime _ _ _ _ _ down (strip _ _ _ _ _ ok) l).
 - exact (retry _ _ _ _ _ _ down yes).
Qed.

Lemma price r t e n :
    Mixed lamp (target r) n e (start ten t) <-> 4*t+4+e<=n.
Proof.
 replace (4*t+4) with (S (4*t+3)) by lia. apply exactFee;[|apply lower].
 replace (S (4*t+3)) with (4*t+4) by lia. apply upper.
Qed.

Lemma priceFour t e n :
    Mixed block full n e (start four t) <-> 3*t+2+e<=n.
Proof.
 replace (3*t+2) with (S (3*t+1)) by lia. apply exactFee;[|apply blockLower].
 replace (S (3*t+1)) with (3*t+2) by lia. apply blockUpper.
Qed.
