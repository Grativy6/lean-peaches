(* An unused old name, or a new name, can absorb a change without
   displacing a retained position. Count how far those names can reach. *)
From Stdlib Require Import Arith PeanoNat Bool Lia List.
Require Import PrefixRead TightSlots ChangedNames SumTools SharedEnds.
Import ListNotations.

Definition active p q f y := (y<?p) && (0<?length (keep q f y)).
Definition near p q f d i y := existsb (fun x=>
    ((f x=?y) && (i<?x/q+d) && (x/q<?i+d))%bool) (seq 0 (p*q)).
Definition covered p q s f d i :=
  existsb (fun y=>negb (active p q f y) && near p q f d i y) (seq 0 s).
Definition away p q s f d i := negb (covered p q s f d i).
Definition old p q s f d i := active p q f i && away p q s f d i.
Definition kept p q s f := weight s (active p q f).
Definition left p q s f d := weight p (away p q s f d).

Lemma active_iff p q f y : active p q f y=true <->
   y<p /\ exists t,t<q /\ f (y*q+t)=y.
Proof.
  unfold active. rewrite andb_true_iff,!Nat.ltb_lt. split.
  - intros [L H]. split;[easy|].
    destruct (keep q f y) as [|t l] eqn:E;[easy|]. exists t. apply member. rewrite E. cbn;auto.
  - intros [L [t [T H]]]. split;[easy|].
    pose proof (proj2 (member q f y t) (conj T H)) as I.
    destruct (keep q f y);[contradiction|cbn;lia].
Qed.
Lemma near_iff p q f d i y : near p q f d i y=true <->
   exists x,x<p*q /\ f x=y /\ i<x/q+d /\ x/q<i+d.
Proof.
  unfold near. rewrite existsb_exists. split.
  - intros [x [X K]]. rewrite !andb_true_iff,Nat.eqb_eq,!Nat.ltb_lt in K.
    apply in_seq in X;exists x;lia.
  - intros [x H]. exists x. rewrite in_seq,!andb_true_iff,Nat.eqb_eq,!Nat.ltb_lt;lia.
Qed.
Lemma distant p q s f d i : away p q s f d i=true <->
   forall x,x<p*q -> f x<s -> i<x/q+d -> x/q<i+d -> active p q f (f x)=true.
Proof.
  unfold away,covered. rewrite negb_true_iff,<-Bool.not_true_iff_false,existsb_exists.
  split.
  - intros N x X F A B. destruct (active p q f (f x)) eqn:E;[easy|].
    exfalso;apply N. exists (f x). rewrite in_seq,andb_true_iff,negb_true_iff,near_iff.
    split;[lia|]. split;[easy|exists x;easy].
  - intros D [y [I H]]. rewrite andb_true_iff,negb_true_iff,near_iff in H.
    destruct H as [E [x [X [<- [A B]]]]]. apply in_seq in I.
    rewrite (D x X ltac:(lia) A B) in E;easy.
Qed.

Lemma neighbor n q f x z :
   0<q -> early n q f -> x<n -> z<n -> f x=f z -> x/q<=z/q+1.
Proof.
  intros Q A X Z E. apply early_iff in A.
  assert (C:x<z+q).
  { destruct (lt_dec z x);[apply A;easy|lia]. }
  pose proof (Nat.div_mod x q ltac:(lia)).
  pose proof (Nat.div_mod z q ltac:(lia)).
  pose proof (Nat.mod_upper_bound z q ltac:(lia)).
  destruct (le_dec (x/q) (z/q+1));nia.
Qed.

Lemma price p q f d y : 0<q -> early (p*q) q f ->
  weight p (fun i=>near p q f d i y)<=2*d.
Proof.
  intros Q A. destruct d.
  - apply Nat.le_trans with (m:=sum p (fun _=>0));[|rewrite constant;lia].
    apply raise. intros i _. unfold tick. destruct (near p q f 0 i y) eqn:E;[|easy].
    apply near_iff in E as [x E];lia.
  - apply (window_price p _ _ (fun i=>i mod (2*S d))).
    + intros;apply Nat.mod_upper_bound;lia.
    + intros i j _ _ I J M.
      apply near_iff in I as [x [X [U H]]]. apply near_iff in J as [z [Z [V L]]].
      pose proof (neighbor _ _ _ _ _ Q A X Z (eq_trans U (eq_sym V))).
      pose proof (neighbor _ _ _ _ _ Q A Z X (eq_trans V (eq_sym U))).
      pose proof (Nat.div_mod i (2*S d) ltac:(lia)). pose proof (Nat.div_mod j (2*S d) ltac:(lia)).
      destruct (Nat.lt_trichotomy (i/(2*S d)) (j/(2*S d))) as [K|[K|K]];nia.
Qed.

Lemma active_bound p q s f d : weight s (old p q s f d) <= left p q s f d.
Proof.
  unfold left. destruct (le_dec s p) as [L|L].
  - unfold weight. assert (D:forall h:Plan,weight s h<=weight p h).
    { intro h. unfold weight. replace p with (s+(p-s)) by lia. rewrite splice;lia. }
    transitivity (sum s (fun i=>tick (away p q s f d i))).
    + apply raise;intros;unfold old,tick;destruct active,away;cbn;lia.
    + apply D.
  - unfold weight. replace s with (p+(s-p)) at 1 by lia. rewrite splice.
    rewrite (equal (s-p) _ (fun _=>0)).
    + rewrite constant,Nat.mul_0_r,Nat.add_0_r.
      apply raise;intros;unfold old,tick;destruct active,away;cbn;lia.
    + intros i _. unfold old,active. destruct (Nat.ltb_spec (p+i) p);[lia|easy].
Qed.

Lemma inactive p q s f :
 weight s (fun y=>negb (active p q f y))+kept p q s f=s.
Proof.
  unfold kept,weight. rewrite <-add. transitivity (sum s (fun _=>1));[|rewrite constant;lia].
  apply equal. intros. unfold tick;destruct active;easy.
Qed.
Lemma coverage p q s f d : 0<q -> early (p*q) q f ->
 p <= left p q s f d + 2*d*(s-kept p q s f).
Proof.
  intros Q A.
  set (cell:=fun i y=>tick (negb (active p q f y) && near p q f d i y)).
  assert (C : p<=left p q s f d + sum p (fun i=>sum s (cell i))).
  { unfold left,weight. rewrite <-add. replace p with (p*1) at 1 by lia. rewrite <-constant.
    apply raise. intros i I. unfold away. destruct (covered p q s f d i) eqn:E.
    - apply exists_cost in E. unfold weight in E. unfold cell. cbn [tick negb Nat.add]. exact E.
    - cbn [tick negb];lia. }
  rewrite (change_order _ _ cell) in C.
  apply (Nat.le_trans _ _ _ C),Nat.add_le_mono_l.
  pose proof (inactive p q s f) as H.
  replace (s-kept p q s f) with (weight s (fun y=>negb (active p q f y))) by lia.
  unfold weight. rewrite <-scale. apply raise. intros y _. unfold cell.
  destruct (active p q f y).
  - cbn [negb andb tick]. rewrite constant;lia.
  - cbn [negb andb]. change (weight p (fun i=>near p q f d i y)<=2*d*1).
    rewrite Nat.mul_1_r;apply price;easy.
Qed.

Lemma advance p q s f d x :
  0<q -> early (p*q) q f -> small (p*q) s f -> x<p*q ->
  away p q s f (S d) (x/q)=true -> old p q s f d (f x)=true.
Proof.
  intros Q A B X H.
  pose proof (proj1 (distant _ _ _ _ _ _) H) as P.
  pose proof (P x X (B _ X) ltac:(lia) ltac:(lia)) as T.
  unfold old;rewrite andb_true_iff. split;[easy|]. apply distant.
  apply active_iff in T as [I [t [U M]]].
  pose proof (inside p q _ _ I U) as Y.
  pose proof (neighbor _ _ _ _ _ Q A Y X M) as R.
  pose proof (neighbor _ _ _ _ _ Q A X Y (eq_sym M)) as J.
  assert (N : (f x*q+t)/q=f x) by (rewrite Nat.add_comm,Nat.div_add,Nat.div_small by lia;easy).
  rewrite N in R,J. intros z Z F G K. apply P;easy || lia.
Qed.
Definition bill p q s f d := weight (p*q)
  (fun x=>away p q s f d (x/q) && moved q f x).
Lemma flow p q s r f g d :
  0<q -> works (p*q) q s r f g ->
  q*left p q s f d + bill p q s f (S d) <= bill p q s f d + r*weight s (old p q s f d).
Proof.
  intros Q [F [G [A C]]].
  assert (R : weight (p*q) (fun x=>away p q s f d (x/q))=q*left p q s f d).
  { unfold weight,left. rewrite blocks. unfold weight. rewrite <-scale. apply equal.
    intros i I. transitivity (sum q (fun _=>tick (away p q s f d i)));[|apply constant].
    apply equal. intros t T. rewrite Nat.add_comm,Nat.div_add,Nat.div_small by lia. easy. }
  rewrite <-R. pose proof (capacity _ _ _ _ _ (old p q s f d) F G C) as M.
  apply Nat.le_trans with (m:=bill p q s f d + sum (p*q) (fun x=>tick (old p q s f d (f x))));
    [|apply Nat.add_le_mono_l;exact M].
  unfold bill,weight. rewrite <-!add. apply raise. intros x X.
  destruct (moved q f x) eqn:E.
  - rewrite !andb_true_r. destruct (away p q s f (S d) (x/q)) eqn:U;
     [rewrite (advance _ _ _ _ _ _ Q A F X U);lia|cbn [tick];lia].
  - rewrite !andb_false_r. unfold moved in E. rewrite negb_false_iff,Nat.eqb_eq in E.
    assert (T : active p q f (f x)=true).
    { apply active_iff. destruct (cuts _ _ _ X Q) as [I [D J]]. split;[lia|].
      exists (x mod q). split;[easy|]. rewrite E,<-J;easy. }
    unfold old. rewrite T,E. cbn [andb tick]. lia.
Qed.

Lemma initial p q s f : 0<q ->
  left p q s f 0=p /\ bill p q s f 0=cost p q f /\ weight s (old p q s f 0)=kept p q s f.
Proof.
  intro Q. assert (R : forall i,away p q s f 0 i=true).
  { intro i;apply distant;intros;lia. }
  split.
  - unfold left,weight. transitivity (sum p (fun _=>1));[|rewrite constant;lia].
    apply equal;intros;rewrite R;easy.
  - split.
    + rewrite <-change_count by easy. unfold bill,weight. apply equal;intros;rewrite R;easy.
    + unfold old,kept,weight. apply equal;intros;unfold old;rewrite R,andb_true_r;easy.
Qed.

Definition floor p q s r f d := (q-r)*(p-2*d*(s-kept p q s f)).
Lemma paid_again p q s r f g d :
  0<q -> r<=q -> works (p*q) q s r f g ->
  floor p q s r f d + bill p q s f (S d) <= bill p q s f d.
Proof.
  intros Q R W. pose proof (flow _ _ _ _ _ _ d Q W) as B.
  pose proof (active_bound p q s f d) as H.
  pose proof (coverage p q s f d Q (proj1 (proj2 (proj2 W)))) as L.
  unfold floor.
  pose proof (Nat.mul_le_mono_l _ _ r H).
  pose proof (Nat.mul_le_mono_l (p-2*d*(s-kept p q s f)) (left p q s f d) (q-r) ltac:(lia)) as F.
  rewrite Nat.mul_sub_distr_r in F;nia.
Qed.

Definition target s :=
   17+(17-2*(s-17))+(17-4*(s-17))+(17-6*(s-17))+(17-8*(s-17)).
Theorem minimum s f g : works 289 17 s 16 f g -> target s<=cost 17 17 f.
Proof.
  intro W.
  assert (M : 19<=s) by (pose proof (proj1 (together 289 17 s 16 ltac:(lia)) (ex_intro _ f (ex_intro _ g W)));lia).
  pose proof (flow 17 17 s 16 f g 0 ltac:(lia) W) as F.
  destruct (initial 17 17 s f ltac:(lia)) as [L [C B]].
  pose proof (active_bound 17 17 s f 0) as H. rewrite B,L in H.
  rewrite L,C,B in F.
  pose proof (paid_again 17 17 s 16 f g 1 ltac:(lia) ltac:(lia) W) as G.
  pose proof (paid_again 17 17 s 16 f g 2 ltac:(lia) ltac:(lia) W) as J.
  pose proof (paid_again 17 17 s 16 f g 3 ltac:(lia) ltac:(lia) W) as Y.
  pose proof (paid_again 17 17 s 16 f g 4 ltac:(lia) ltac:(lia) W) as X.
  unfold target. unfold floor in G,J,Y,X.
  assert (D : kept 17 17 s f=17 \/ kept 17 17 s f=16 \/ kept 17 17 s f<=15) by lia.
  destruct D as [D|[D|D]];lia.
Qed.
