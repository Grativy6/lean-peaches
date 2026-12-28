From Stdlib Require Import Arith Bool Lia.
Require Import Fault.

Lemma lead g f (D:nat->Prop) (x:View) (lx:legal g x)
    (extra:nat->nat) (mono:forall u v,u<=v->extra u<=extra v)
    (cont:forall (b:bool) (r m:nat) (a:Pool),
       r+extra r<=m ->
       (forall i k,a i k->D i /\ x i=b /\ k<=r)->Win g f m a)
    t n (p:Pool) yes no (cap:2*t+1+extra t<=n+yes+no)
    (Y:yes<=t+1) (N:no<=t+1)
    (ok:forall s k,p s k->D s /\ k+(if x s then no else yes)<=t) :
    Win g f n p.
Proof.
  assert (finish:forall n (p:Pool) yes no,
    2*t+1+extra t<=n+yes+no -> yes<=t+1 -> no<=t+1 ->
    (forall s k,p s k->D s /\ k+(if x s then no else yes)<=t) ->
    (t<yes \/ t<no) -> Win g f n p).
  { intros m a j k h l r u high.
    destruct (le_lt_dec j t); destruct (le_lt_dec k t).
    - lia.
    - apply (cont false (t-j)).
      + pose proof (mono (t-j) t ltac:(lia)). lia.
      + intros i v hv. destruct (u i v hv) as [d z]. split;[auto|].
        destruct (x i);auto;lia.
    - apply (cont true (t-k)).
      + pose proof (mono (t-k) t ltac:(lia)). lia.
      + intros i v hv. destruct (u i v hv) as [d z]. split;[auto|].
        destruct (x i);auto;lia.
    - apply stop. intros i z v _ hv _. destruct (u i v hv) as [_ h']. destruct (x i);lia. }
  revert p yes no cap Y N ok.
  induction n;intros p yes no cap Y N ok.
  - apply (finish _ _ _ _ cap Y N ok). lia.
  - destruct (le_lt_dec yes t);[|apply (finish _ _ _ _ cap Y N ok);auto].
    destruct (le_lt_dec no t);[|apply (finish _ _ _ _ cap Y N ok);auto].
    exists x. split;[assumption|]. intros [|].
    + apply (IHn _ (S yes) no);try lia. intros s k h.
      destruct (ok s _ h) as [d u]. split;[auto|]. unfold diff in u.
      destruct (x s);simpl in *;lia.
    + apply (IHn _ yes (S no));try lia. intros s k h.
      destruct (ok s _ h) as [d u]. split;[auto|]. unfold diff in u.
      destruct (x s);simpl in *;lia.
Qed.

Record Trio (g:Panel) (f:Label) (D:nat->Prop) (x y z:View):Prop := {
  leftQ : legal g x;
  midQ : legal g y;
  rightQ : legal g z;
  variety : forall s,D s -> x s<>y s \/ y s<>z s;
  identify : forall s u,D s->D u->x s=x u->y s=y u->z s=z u->f s=f u
}.
Arguments leftQ {g f D x y z} _.
Arguments midQ {g f D x y z} _.
Arguments rightQ {g f D x y z} _.
Arguments variety {g f D x y z} _.
Arguments identify {g f D x y z} _.

Lemma swap {g f D x y z} (h:Trio g f D x y z) : Trio g f D x z y.
Proof.
  destruct h as [a b c v i]. constructor;try assumption.
  - intros s l. specialize (v s l). destruct(x s),(y s),(z s); intuition congruence.
  - intros s u r t A B C. apply i;auto.
Qed.
Lemma flipEq (a b:bool) (h:negb a=negb b) : a=b.
Proof. destruct a,b;simpl in *;congruence. Qed.
Lemma turn {g f D x y z} (h:Trio g f D x y z) : Trio g f D (inv z) (inv y) (inv x).
Proof.
  destruct h as [a b c v i]. constructor;try (apply mirror;assumption).
  - intros s l. specialize (v s l). unfold inv. destruct(x s),(y s),(z s); intuition congruence.
  - intros s u r t A B C. unfold inv in *. apply i;auto; apply flipEq; assumption.
Qed.

Definition loss (a m b:nat) (x y z:bool) :=
  (if x then a else 0) + (if y then 0 else m) + (if z then 0 else b).
Definition Covers (D:nat->Prop) (x y z:View) (p:Pool) a m b r :=
  forall s k,p s k -> D s /\ k+loss a m b (x s) (y s) (z s)<=r.

Lemma settled g f D x y z p a m b r (h:Trio g f D x y z)
    (high:r<m) (ord:m<=b) (pay:Covers D x y z p a m b r) n : Win g f n p.
Proof.
  assert (force:forall s k,p s k->D s /\ x s=false /\ y s=true /\ z s=true).
  { intros s k hs. destruct (pay s k hs) as [d u]. pose proof (variety h s d).
    split;auto. destruct (x s),(y s),(z s);unfold loss in *; simpl in u; try lia; intuition congruence. }
  apply stop. intros i j l k hi hj.
  destruct (force i _ hi) as [s [A [B C]]]. destruct (force j _ hj) as [t [E [F G]]].
  apply (identify h);congruence.
Qed.

Ltac checkBill pay h x y z :=
  intros s k hs; destruct (pay s _ hs) as [d u]; split; [assumption|];
  pose proof (variety h s d) as v;unfold inv in *;
  destruct (x s),(y s),(z s);unfold loss,diff in *;cbn [eqb negb] in *;try lia; intuition congruence.

Theorem triple g f D n x y z (h:Trio g f D x y z) p a m b c r
    (pay:Covers D x y z p a m b r)
    (ord:m<=b) (left:a<=c+1) (right:b<=m+c+1)
    (span:a+b<=r+c+2) (room:3*r+c+3<=n+a+m+b) : Win g f n p.
Proof.
  revert x y z h p a m b c r pay ord left right span room.
  induction n;intros x y z h p a m b c r pay ord left right span room.
  - eapply settled;[exact h| |exact ord|exact pay]. lia.
  - destruct (le_lt_dec m r) as [live|done].
    2:{ eapply settled;[exact h|exact done|exact ord|exact pay]. }
    assert (empty:forall w:Pool,(forall s k,w s k->False)->Win g f n w).
    { intros w e. apply stop. intros s u k j hs _. exfalso. exact (e s k hs). }
    destruct (Nat.eq_dec m 0) as [mz|mp].
    + exists y. split;[exact (midQ h)|]. intros [|].
      * destruct (Nat.eq_dec m b).
        -- apply (IHn _ _ _ (swap h) _ a b (S m) c r);try lia; checkBill pay h x y z.
        -- apply (IHn _ _ _ h _ a (S m) b c r);try lia; checkBill pay h x y z.
      * destruct (Nat.eq_dec a 0).
        -- apply (IHn _ _ _ (swap (turn h)) _ b 0 1 c r);try lia; checkBill pay h x y z.
        -- apply (IHn _ _ _ (turn h) _ b 1 a c r);try lia; checkBill pay h x y z.
    + destruct (Nat.eq_dec a 0).
      * exists x. split;[exact (leftQ h)|]. intros [|].
        -- destruct (Nat.eq_dec r 0).
           ++ apply empty. intros s k hs. destruct (pay s _ hs) as [d u].
              pose proof (variety h s d). destruct (x s),(y s),(z s);
                 unfold loss,diff in u;cbn [eqb] in u;try lia;intuition congruence.
           ++ apply (IHn _ _ _ h _ 0 (m-1) (b-1) c (r-1));try lia;checkBill pay h x y z.
        -- apply (IHn _ _ _ h _ 1 m b c r);try lia;checkBill pay h x y z.
      * exists y. split;[exact (midQ h)|]. intros [|].
        -- destruct (Nat.eq_dec m b).
           ++ apply (IHn _ _ _ (swap h) _ a b (S m) c r);try lia; checkBill pay h x y z.
           ++ apply (IHn _ _ _ h _ a (S m) b c r);try lia; checkBill pay h x y z.
        -- destruct (Nat.eq_dec r 0).
           ++ apply empty. intros s k hs. destruct (pay s _ hs) as [d u].
              destruct (x s),(y s),(z s);unfold loss,diff in u;cbn [eqb] in u;lia.
           ++ apply (IHn _ _ _ h _ a (m-1) b (S c) (r-1));try lia;checkBill pay h x y z.
Qed.
