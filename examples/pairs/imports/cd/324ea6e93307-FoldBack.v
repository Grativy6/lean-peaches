From Stdlib Require Import Arith PeanoNat Lia.
Open Scope nat_scope.

Definition word := nat -> nat.
Definition enters (T L : word) i := T i=2 /\ L i=0.
Definition paired a d i j := (i+j) mod 2^d=(a-1) mod 2^d.
Definition localOK (T L R G:word) :=
  forall i, T i<=2 /\ 1<=R i /\ G i+L i+R i=T i+1 /\ (G i=0 \/ 2<=G i).
Definition down d (T L G:word) := forall i, enters T L (i+2^d) ->
  enters T L i /\ G (i+2^d)=G i.
Definition far a d (T L G:word) := forall i, enters T L i ->
  forall b, exists j, b<=j /\ paired a d i j /\ enters T L j /\ G i=G j.
Definition reflects a d (T L R G:word) := forall i j, paired a d i j ->
  (enters T L i <-> enters T L j) /\ G i=G j /\ (R i=3 <-> R j=3).

Lemma pos d : 0<2^d.
Proof. pose proof (Nat.pow_nonzero 2 d ltac:(lia));lia. Qed.

Lemma flip a d i j : paired a d i j -> paired a d j i.
Proof. unfold paired;rewrite Nat.add_comm;trivial. Qed.

Lemma large a d i b : exists j,b<=j /\ paired a d i j.
Proof.
  set (p:=2^d). assert (hp:0<p) by apply pos.
  exists (a-1+(b+i)*p-i). split;[nia|].
  unfold paired. fold p. replace (i+(a-1+(b+i)*p-i)) with (a-1+(b+i)*p) by nia.
  apply Nat.Div0.mod_add.
Qed.

Lemma same_period d x y (h:x mod 2^d=y mod 2^d) (le:x<=y) :
    exists u,y=x+u*2^d.
Proof.
  pose proof (pos d).
  pose proof (Nat.div_mod x (2^d) ltac:(lia)).
  pose proof (Nat.div_mod y (2^d) ltac:(lia)).
  exists (y/2^d-x/2^d). nia.
Qed.

Lemma low d e x y (h:x mod 2^d=y mod 2^d) (le:e<=d) :
    x mod 2^e=y mod 2^e.
Proof.
  assert (f:forall a b,a mod 2^d=b mod 2^d -> a<=b -> a mod 2^e=b mod 2^e).
  { intros a b eq bound. destruct (same_period _ _ _ eq bound) as [u ->].
    replace (u*2^d) with (u*2^(d-e)*2^e).
    - rewrite Nat.Div0.mod_add. reflexivity.
    - rewrite <-Nat.mul_assoc,<-Nat.pow_add_r. f_equal;f_equal;lia. }
  destruct (Nat.le_ge_cases x y);[apply f|symmetry;apply f];auto.
Qed.

Lemma partner a d i j k (q:paired a d i j) (s:paired a d i k) : j mod 2^d=k mod 2^d.
Proof.
  assert (f:forall x y,paired a d i x -> paired a d i y -> x<=y -> x mod 2^d=y mod 2^d).
  { intros x y c t le. unfold paired in c,t.
    destruct (same_period d (i+x) (i+y) ltac:(congruence) ltac:(lia)) as [u h].
    replace y with (x+u*2^d) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
  destruct (Nat.le_ge_cases j k);[apply f|symmetry;apply f];auto.
Qed.

Lemma descend d T L G (step:down d T L G) i t (h:enters T L (i+t*2^d)) :
    enters T L i /\ G (i+t*2^d)=G i.
Proof.
  induction t as [|t ih].
  - rewrite Nat.mul_0_l,Nat.add_0_r in *. auto.
  - replace (i+S t*2^d) with (i+t*2^d+2^d) in * by nia.
    destruct (step _ h) as [q e]. rewrite e. auto.
Qed.

Theorem two_legs a d T L R G (loc:localOK T L R G) :
  reflects a d T L R G <-> down d T L G /\ far a d T L G.
Proof.
  split.
  - intro eq;split.
    + intros i live. destruct (large a d i 0) as [j [_ p]].
      assert (u:paired a d (i+2^d) j).
      { unfold paired. replace (i+2^d+j) with (i+j+1*2^d) by lia.
        rewrite Nat.Div0.mod_add. exact p. }
      destruct (eq _ _ u) as [s [k _]]. destruct (eq _ _ p) as [r [l _]].
      split;[tauto|congruence].
    + intros i h b. destruct (large a d i b) as [j [le p]].
      destruct (eq _ _ p) as [s [k _]]. exists j. split;[exact le|].
      split;[exact p|]. tauto.
  - intros [step distant].
    assert (carry:forall i j,paired a d i j->enters T L i->enters T L j /\ G i=G j).
    { intros i j p m. destruct (distant i m j) as [k [ge [r [z w]]]].
      destruct (same_period d j k (partner _ _ _ _ _ p r) ge) as [t e].
      rewrite e in z,w. destruct (descend d T L G step j t z). split;[auto|congruence]. }
    intros i j pair.
    assert (x:enters T L i <-> enters T L j).
    { split;intro v;[apply (carry _ _ pair v)|apply (carry _ _ (flip _ _ _ _ pair) v)]. }
    pose proof (loc i) as ui. pose proof (loc j) as uj.
    assert (h:G i=G j).
    { destruct (Nat.eq_dec (T i) 2), (Nat.eq_dec (L i) 0).
      - apply (carry _ _ pair);split;auto.
      - unfold enters in x;lia.
      - unfold enters in x;lia.
      - unfold enters in x;lia. }
    split;[auto|]. split;[auto|]. unfold enters in x;lia.
Qed.
