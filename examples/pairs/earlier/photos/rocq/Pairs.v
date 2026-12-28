From Stdlib Require Import Arith Lia Bool.
Require Import TwoCovers ThreeCovers Tally Sales Cost.
Definition paired m (p:Mask) := forall t,2*t+2<m -> p (2*t+1)=p (2*t+2).

Lemma alternates s t i : i mod 2=1 ->
 asN (other s 0 i (2*t+1)) + asN (other s 0 i (2*t+2))=1.
Proof.
 intro O. rewrite !sale_side.
 destruct (Nat.leb_spec i 0),(Nat.leb_spec i (2*t+1)),(Nat.leb_spec i (2*t+2));
  try lia; parityH i;parityH (0+(2*t+1));parityH (0+(2*t+2));
  parityH (1+0+(2*t+1));parityH (1+0+(2*t+2));lia.
Qed.
Theorem pair_count t p s i : paired (2*t+1) p -> i mod 2=1 ->
 2*diff (2*t+1) p s 0 i+asN (p 0)=Width (2*t+1) p.
Proof.
 intros P O. induction t as [|t IH].
 - change (2*(0+asN (p 0 && other s 0 i 0))+asN (p 0)=0+asN (p 0)).
   unfold other. rewrite Nat.eqb_refl. cbn [negb]. rewrite andb_false_r. cbn [asN]. lia.
 - specialize (IH ltac:(intros u U;apply P;lia)). specialize (P t ltac:(lia)).
   replace (2*S t+1) with (S (S (2*t+1))) by lia.
   unfold diff in *. rewrite !step.
   change (2*(Width (2*t+1) (rivals p s 0 i)+asN (p (2*t+1)&&other s 0 i (2*t+1))+
      asN (p (S (2*t+1))&&other s 0 i (S (2*t+1))))+asN (p 0)=Width (2*t+1) p +asN (p (2*t+1))+asN (p (S (2*t+1)))).
   replace (S (2*t+1)) with (2*t+2) by lia.
   pose proof (alternates s t i O). rewrite P. destruct (p (2*t+2));cbn [andb];try lia.
   all: change (asN false) with 0 in *;change (asN true) with 1 in *;lia.
Qed.

Lemma restored m p s i : m<=i -> diff m p s 0 i=diff m p s 0 m.
Proof.
 intro L. unfold diff,Width. apply equal. intros j J.
 unfold rivals. destruct (p j);[cbn [andb]|reflexivity].
 rewrite !sale_side. destruct (Nat.leb_spec i j),(Nat.leb_spec i 0),
       (Nat.leb_spec m j),(Nat.leb_spec m 0);lia.
Qed.
Lemma remove_zero m (p:Mask) : 0<m -> p 0=true -> Width m (away p 0)+1=Width m p.
Proof.
 intros M A. pose proof (at_mark m 0) as E. rewrite (proj2 (Nat.ltb_lt 0 m) M) in E.
 change (sum m (entries (away p 0))+1=sum m (entries p)).
 rewrite <-E,<-sum_add. apply equal. intros j _. unfold entries,away,mark.
 destruct (Nat.eqb_spec j 0);[subst;rewrite A|destruct (p j)];reflexivity.
Qed.

Theorem paired_bound t p s h i : p 0=true -> paired (2*t+1) p ->
 Width (2*t+1) p=2*h+1 -> h<=diff (2*t+1) p s 0 i<=h+1.
Proof.
 intros A P W.
 assert (allOdd:forall j,j mod 2=1 -> diff (2*t+1) p s 0 j=h).
 { intros j J. pose proof (pair_count _ _ s _ P J) as E. rewrite A in E.
   change (asN true) with 1 in E;lia. }
 destruct (Nat.eq_dec (i mod 2) 1);[rewrite allOdd by assumption;lia|].
 destruct (le_lt_dec (2*t+1) i).
 - rewrite (restored _ _ _ _ l). rewrite allOdd;[lia|parityH (2*t+1);lia].
 - destruct i.
   + pose proof (two_sides (2*t+1) p s 0) as S. rewrite (allOdd 1 eq_refl) in S.
     pose proof (remove_zero (2*t+1) p ltac:(lia) A);lia.
   + assert (i mod 2=1) by (parityH i;parityH (S i);lia).
     pose proof (move (2*t+1) s i p ltac:(parityH i;lia) ltac:(lia)) as Y.
     rewrite (allOdd i H),H in Y. cbn [Nat.eqb] in Y.
     unfold asN in Y. destruct (p i);lia.
Qed.
Lemma larger n m p : n<=m -> Width n p<=Width m p.
Proof. intro L. induction L;[auto|rewrite step;lia]. Qed.
Theorem give t h m p q s : p 0=true -> paired (2*t+1) p ->
 Width (2*t+1) p=2*h+1 -> 2*t+1<=m ->
 (forall i,i<2*t+1 -> p i=true -> q i=true) -> strong m h s 0 q.
Proof.
 intros A P W M B.
 assert (more:forall r,Width (2*t+1) (Join p r)<=Width m (Join q r)).
 { intro r. eapply Nat.le_trans;[|apply (larger _ _ _ M)].
   apply mono. intros j J T. unfold Join,andBit in *. apply andb_true_iff in T.
   apply andb_true_iff. split;[apply B|];tauto. }
 split;intros i _;pose proof (paired_bound _ _ s _ i A P W).
 - eapply Nat.le_trans;[|exact (more (other s 0 i))]. exact (proj1 H).
 - pose proof (apart (2*t+1) p s 0 i). eapply Nat.le_trans;[|exact (more (fun j=>negb (other s 0 i j)))].
   change (h<=Width (2*t+1) (matchesAt p s 0 i));lia.
Qed.
