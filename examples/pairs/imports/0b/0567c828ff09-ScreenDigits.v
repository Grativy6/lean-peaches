(* The parity gate and the overlapping blank windows from #136.
   Positions are numbered from the left, starting at 1. *)
From Stdlib Require Import Arith PeanoNat Lia List.
Require BandCount.
Open Scope nat_scope.
Definition word := nat->bool.
Definition digits m t : word := fun j=>Nat.testbit t (m-j).

Definition head p := if p=?4 then 13 else 2*p+6.
Definition width m := head (Nat.log2 m).
Definition asked m j := j=m \/ 2<=j<=width m.
Definition pick m : word := fun j=>orb (j=?m) (andb (2<=?j) (j<=?width m)).
Definition price m (D:word) := BandCount.total m (fun i=>D (S i)).
Definition blank x s := forall j,s<j<=head s -> x j=false.
Definition bit (u:bool) := if u then 1 else 0.
Definition front (x:word) := 256*bit (x 2)+128*bit (x 3)+64*bit (x 4)+
  32*bit (x 5)+16*bit (x 6)+8*bit (x 7)+4*bit (x 8)+2*bit (x 9)+bit (x 10).
Definition strip u := 128<=u<133 \/ 256<=u<266 \/ 384<=u<398.
Definition gate m (x:word) := (x m=true /\ strip (front x)) \/
     exists s,4<=s<=Nat.log2 m /\ blank x s.
Definition like m (D x y:word) := forall i,1<=i<=m -> D i=true -> x i=y i.
Definition decides m (D:word) := forall a b, 1<=a<=2^(m-1) -> 1<=b<=2^(m-1) ->
   like m D (digits m a) (digits m b) -> (gate m (digits m a) <-> gate m (digits m b)).
Lemma pick_ok m j : pick m j=true <-> asked m j.
Proof.
  unfold pick,asked. rewrite Bool.orb_true_iff,Bool.andb_true_iff,Nat.eqb_eq,!Nat.leb_le. easy.
Qed.

Lemma tall m : 28<=m -> 4<=Nat.log2 m /\ 13<=width m<m.
Proof.
  intro L. assert (P:4<=Nat.log2 m) by (apply (proj1 (Nat.log2_le_pow2 m 4 ltac:(lia)));change (16<=m);lia).
  pose proof (Nat.log2_spec m ltac:(lia)). unfold width,head.
  split;[exact P|]. set (p:=Nat.log2 m) in *. destruct (p=?4) eqn:E;[lia|].
  apply Nat.eqb_neq in E. assert (J:5<=p) by lia.
  assert (X:2*p+6<2^p).
  { clear - J. induction J;[cbn;lia|]. rewrite Nat.pow_succ_r by lia. lia. }
  lia.
Qed.
Lemma increasing i j : 4<=i -> i<j -> head i<head j.
Proof.
  unfold head. intros L E. destruct (i=?4) eqn:A,(j=?4) eqn:B;
    (apply Nat.eqb_eq in A || apply Nat.eqb_neq in A);
    (apply Nat.eqb_eq in B || apply Nat.eqb_neq in B);lia.
Qed.
Lemma room m i : 28<=m -> 4<=i<=Nat.log2 m -> i<head i /\ 10<head i /\ head i<=width m /\ width m<m.
Proof.
  intros L B. pose proof (tall _ L).
  assert (K:head i<=width m).
  { unfold width. destruct (Nat.eq_dec i (Nat.log2 m));[now subst|].
    apply Nat.lt_le_incl,increasing;lia. }
  split;[unfold head;destruct (i=?4) eqn:A;[apply Nat.eqb_eq in A|];lia|].
  split;[unfold head;destruct (i=?4);lia|lia].
Qed.

Lemma respect m (x y:word) : 28<=m ->
   (forall j,asked m j -> x j=y j) -> (gate m x <-> gate m y).
Proof.
  intros L T. pose proof (tall _ L).
  assert (A:front x=front y).
  { unfold front. do 9 (rewrite T by (unfold asked;lia)). reflexivity. }
  unfold gate. rewrite A,(T m (or_introl eq_refl)). split.
  - intros [P|[s [B W]]];[now left|]. right. exists s. split;[easy|].
    pose proof (room _ _ L B). intros i J. rewrite <-T by (unfold asked;lia). now apply W.
  - intros [P|[s [B W]]];[now left|]. right. exists s. split;[easy|].
    pose proof (room _ _ L B). intros i J. rewrite T by (unfold asked;lia). now apply W.
Qed.
Lemma enough m D : 28<=m -> (forall j, asked m j -> D j=true) -> decides m D.
Proof.
  intros L K a b A B W. apply respect;[exact L|].
  intros i E. apply W;[pose proof (tall _ L);unfold asked in E;lia|auto].
Qed.

(* Every finite word with zero high bit and a lower one is an actual,
   positive row in the user's range. *)
Lemma write h (x:word) : exists t, t<2^h /\ forall j,j<h->Nat.testbit t j=x j.
Proof.
  revert x. induction h;intro x.
  - exists 0;split;[cbn;lia|intros;lia].
  - destruct (IHh (fun i=>x (S i))) as [t [T P]]. rewrite Nat.pow_succ_r by lia.
    destruct (x 0) eqn:E.
    + exists (2*t+1). split;[lia|]. intros [|j] J.
      * now rewrite Nat.testbit_odd_0.
      * rewrite Nat.testbit_odd_succ by lia. apply P;lia.
    + exists (2*t). split;[lia|]. intros [|j] J.
      * now rewrite Nat.testbit_even_0.
      * rewrite Nat.testbit_even_succ by lia. apply P;lia.
Qed.
Definition usable m (x:word) := x 1=false /\ exists i,2<=i<=m /\ x i=true.
Lemma realize m x : 28<=m -> usable m x ->
   exists t,1<=t<=2^(m-1) /\ forall j,1<=j<=m -> digits m t j=x j.
Proof.
  intros L [A [i [I X]]].
  destruct (write (m-1) (fun z=>x (m-z))) as [t [T P]].
  assert (R:forall j,1<=j<=m -> digits m t j=x j).
  { intros j J. unfold digits. destruct (Nat.eq_dec j 1) as [->|N].
    - rewrite A. destruct (Nat.eq_dec t 0) as [->|V];[now rewrite Nat.bits_0|].
      apply Nat.bits_above_log2. exact ((proj1 (Nat.log2_lt_pow2 t (m-1) ltac:(lia))) T).
    - rewrite P by lia. now replace (m-(m-j)) with j by lia. }
  exists t. split;[|exact R].
  assert (U:t<>0).
  { intro E. subst t. specialize (R i ltac:(lia)). unfold digits in R.
    rewrite Nat.bits_0,X in R. discriminate. }
  lia.
Qed.

Definition detects m j := exists x y,usable m x /\ usable m y /\
  gate m x /\ ~gate m y /\ forall i,i<>j->x i=y i.

Lemma essential m D j : 28<=m -> decides m D -> detects m j -> D j=true.
Proof.
  intros L H [x [y [U [V [P [Q S]]]]]].
  destruct (realize _ _ L U) as [a [A X]], (realize _ _ L V) as [b [B Y]].
  pose proof (tall _ L).
  destruct (D j) eqn:J;[easy|]. exfalso. apply Q.
  apply (proj1 (respect m (digits m b) y L ltac:(intros i I;apply Y;unfold asked in I;lia))).
  apply (proj1 (H a b A B ltac:(intros i I T;rewrite X,Y by lia;apply S;congruence))).
  apply (proj2 (respect m (digits m a) x L ltac:(intros i I;apply X;unfold asked in I;lia)));easy.
Qed.

Definition bed m s i :=
   andb ((2<=?i) && (i<?m)) (orb (i<=?s) (head s<?i)).
Lemma open_bed m s i : bed m s i=true <-> 2<=i<m /\ (i<=s \/ head s<i).
Proof.
  unfold bed. rewrite !Bool.andb_true_iff,Bool.orb_true_iff,!Nat.leb_le,!Nat.ltb_lt.
  reflexivity.
Qed.
Lemma shut_bed m s i : s<i<=head s -> bed m s i=false.
Proof.
  intro I. destruct (bed m s i) eqn:E;[apply open_bed in E;lia|easy].
Qed.

Lemma window m j s : 28<=m -> 4<=s<=Nat.log2 m -> s<j<=head s -> detects m j.
Proof.
  intros L S J. pose proof (room _ _ L S).
  set (x:=bed m s). set (y:=fun i=>orb (i=?j) (x i)).
  assert (X:x 1=false) by (unfold x,bed;easy).
  assert (Y:x 2=true) by (apply open_bed;lia).
  assert (M:x m=false).
  { unfold x. destruct (bed m s m) eqn:K;[apply open_bed in K;lia|easy]. }
  assert (A:forall i,i<>j->x i=y i).
  { intros i D. unfold y. now rewrite (proj2 (Nat.eqb_neq _ _) D). }
  exists x,y. split;[split;[easy|exists 2;split;[lia|easy]]|].
  split;[split;[rewrite <-A by lia;easy|exists 2;rewrite <-A by lia;split;[lia|easy]]|].
  split;[right;exists s;split;[easy|intros i I;apply shut_bed;lia]|].
  split;[|exact A]. intros [[B _]|[r [R B]]].
  - rewrite <-A,M in B by lia. discriminate.
  - pose proof (room _ _ L R). destruct (Nat.lt_trichotomy r s) as [D|[D|D]].
    + specialize (B (r+1) ltac:(lia)). rewrite <-A in B by lia.
      assert (x (r+1)=true) by (apply open_bed;lia). congruence.
    + subst r. specialize (B j ltac:(lia)). unfold y in B. rewrite Nat.eqb_refl in B. discriminate.
    + specialize (B (head r) ltac:(lia)).
      pose proof (increasing _ _ (proj1 S) D). rewrite <-A in B by lia.
      assert (x (head r)=true) by (apply open_bed;lia). congruence.
Qed.
Lemma middle m j : 28<=m -> 5<=j<=width m -> detects m j.
Proof.
  intros L J. pose proof (tall _ L).
  destruct (le_dec j (Nat.log2 m)).
  - pose proof (room m (j-1) L ltac:(lia)).
    apply (window m j (j-1));lia.
  - change (5<=j<=head (Nat.log2 m)) in J. apply (window m j (Nat.log2 m));lia.
Qed.

Definition high a i := orb (a=?i) (10<?i).
Definition flip (x:word) j i := if i=?j then negb (x i) else x i.
Lemma upper m a j : 28<=m -> 2<=a<=3 -> (2<=j<=4 \/ j=m) ->
   strip (front (high a)) ->
   (j<>m -> ~strip (front (flip (high a) j))) -> detects m j.
Proof.
  intros L A J V N. set (x:=high a). set (y:=flip x j).
  assert (D:forall i,i<>j -> x i=y i)
    by (intros i E;unfold y,flip;now rewrite (proj2 (Nat.eqb_neq _ _) E)).
  assert (X:x 1=false).
  { unfold x,high. now rewrite (proj2 (Nat.eqb_neq a 1) ltac:(lia)). }
  assert (T:forall i,10<i -> x i=true).
  { intros i H. unfold x,high. rewrite (proj2 (Nat.ltb_lt _ _) H). apply Bool.orb_true_r. }
  exists x,y. split;[split;[easy|exists 11;split;[lia|apply T;lia]]|].
  split;[split;[rewrite <-D by lia;easy|exists 11;split;[lia|rewrite <-D by lia;apply T;lia]]|].
  split;[left;split;[apply T;lia|easy]|]. split;[|easy].
  intros [[Y K]|[s [I B]]].
  - apply N;[intro E;subst j|exact K].
    unfold y,flip in Y. rewrite Nat.eqb_refl,T in Y by lia. discriminate.
  - pose proof (room _ _ L I). specialize (B (head s) ltac:(lia)).
    rewrite <-D,T in B by lia. discriminate.
Qed.
Lemma all_digits m j : 28<=m -> asked m j -> detects m j.
Proof.
  intros L [->|J].
  - apply (upper m 3 m);try lia. unfold strip;vm_compute;lia.
  - destruct (le_dec 5 j) as [U|U];[apply middle;lia|].
    assert (S:j=2 \/ j=3 \/ j=4) by lia.
    destruct S as [->|[->| ->]];[apply (upper m 2 2)|apply (upper m 3 3)|apply (upper m 3 4)];
      try lia;unfold strip;vm_compute;lia.
Qed.

Theorem description m D : 28<=m ->
   (decides m D <-> forall j,asked m j -> D j=true).
Proof.
  intro L. split;[intros H j J;apply (essential _ _ _ L H);now apply all_digits|apply enough;exact L].
Qed.

Lemma mono n (p q:word) : (forall i,p i=true -> q i=true) ->
   BandCount.total n p<=BandCount.total n q.
Proof.
  intro H. induction n;[easy|]. cbn [BandCount.total].
  specialize (H n). destruct (p n),(q n);try lia;congruence.
Qed.
Lemma middle_price m n : n<m ->
   BandCount.total n (fun i=>pick m (S i))=Nat.min (width m) n-1.
Proof.
  induction n;intro H.
  - cbn [BandCount.total]. lia.
  - cbn [BandCount.total]. rewrite IHn by lia.
    destruct (pick m (S n)) eqn:E.
    + apply pick_ok in E. unfold asked in E. lia.
    + assert (~asked m (S n)) by (intro T;apply pick_ok in T;congruence).
      unfold asked in *. lia.
Qed.
Lemma exact_price m : 28<=m -> price m (pick m)=width m.
Proof.
  intro L. pose proof (tall _ L).
  unfold price. replace m with (S (m-1)) at 1 by lia. cbn [BandCount.total].
  rewrite middle_price by lia. rewrite (proj2 (pick_ok m (S (m-1))) ltac:(unfold asked;lia)).
  lia.
Qed.
Theorem minimal m D : 28<=m -> decides m D -> width m<=price m D.
Proof.
  intros L T. rewrite <-(exact_price m L) at 1.
  apply mono. intros i J. apply (proj1 (description m D L) T). now apply pick_ok.
Qed.
