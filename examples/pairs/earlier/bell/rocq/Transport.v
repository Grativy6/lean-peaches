From Stdlib Require Import Arith Lia Bool List.
Require Import Bell Runs.
Import ListNotations.
Definition Domain:=Card->Prop.
Definition Link:=Card->Card->Prop.
Definition live n (p:Mask) u:= Legal n u /\ p (cut u-1)=true.
Definition knows (P:Domain) (log:Card->nat) :=
 forall u v, P u -> P v -> log u=log v -> repair u=repair v.
Definition adaptive n P q := exists t,height t<=q /\ knows P (record n t).
Definition fixed n (P:Domain) q :=
 exists xs:list nat,length xs<=q /\ forall u v,P u -> P v ->
   (forall i, In i xs -> i<n -> (qty u i=1 <-> qty v i=1)) -> repair u=repair v.
Definition Tests n m (R:Link) :=
 forall i,i<n -> exists j,j<m /\
   ((forall u v,R u v -> (qty u i=1 <-> qty v j=1)) \/
    (forall u v,R u v -> (qty u i=1 <-> qty v j<>1))).
Definition Carries n m (P Q:Domain) (R:Link) :=
 Tests n m R /\ (forall v,Q v -> exists u,P u /\ R u v) /\
  forall u v x y,R u x -> R v y -> repair u=repair v -> repair x=repair y.

Theorem tree n m R t : Tests n m R ->
 exists w,height w<=height t /\ forall u v x y,R u x -> R v y ->
   logAt m x w=logAt m y w -> logAt n u t=logAt n v t.
Proof.
 intro H. induction t as [|i l [L [d f]] r [T [e g]]].
 - exists leaf. cbn. auto.
 - destruct (lt_dec i n) as [I|I].
   + destruct (H i I) as [j [J [S|S]]].
     * exists (ask j L T). split;[cbn [height];lia|].
       intros u v x y U V Eq. destruct (same _ _ _ _ _ _ Eq) as [A B].
       specialize (f u v x y U V). specialize (g u v x y U V).
       pose proof (S _ _ U). pose proof (S _ _ V).
       cbn [logAt]. unfold read in A,B |- *.
       rewrite (proj2 (Nat.ltb_lt i n) I).
       rewrite (proj2 (Nat.ltb_lt j m) J) in A,B.
       destruct (Nat.eqb_spec (qty x j) 1),(Nat.eqb_spec (qty u i) 1),(Nat.eqb_spec (qty v i) 1);lia.
     * exists (ask j T L). split;[cbn [height];lia|].
       intros u v x y U V Eq. destruct (same _ _ _ _ _ _ Eq) as [A B].
       specialize (f u v x y U V). specialize (g u v x y U V).
       pose proof (S _ _ U). pose proof (S _ _ V).
       cbn [logAt]. unfold read in A,B |- *.
       rewrite (proj2 (Nat.ltb_lt i n) I).
       rewrite (proj2 (Nat.ltb_lt j m) J) in A,B.
       destruct (Nat.eqb_spec (qty x j) 1),(Nat.eqb_spec (qty u i) 1),(Nat.eqb_spec (qty v i) 1);lia.
   + exists L. split;[cbn [height];lia|].
     intros u v x y U V Eq. cbn [logAt]. unfold read. rewrite (proj2 (Nat.ltb_ge i n) ltac:(lia)).
     rewrite (f u v x y U V Eq);auto.
Qed.

Theorem move n m P Q R q : Carries n m P Q R -> adaptive n P q -> adaptive m Q q.
Proof.
 intros [H [A B]] [t [D F]].
 destruct (tree _ _ _ t H) as [w [E G]]. exists w. split;[lia|].
 intros x y X Y L. destruct (A x X) as [u [U I]], (A y Y) as [v [V J]].
 apply (B u v x y I J). apply (F u v U V). exact (G u v x y I J L).
Qed.
Lemma panel n m R (xs:list nat) : Tests n m R ->
 exists ys:list nat,length ys<=length xs /\ forall u v x y,R u x -> R v y ->
 (forall j,In j ys -> j<m -> (qty x j=1 <-> qty y j=1)) ->
 forall i,In i xs -> i<n -> (qty u i=1 <-> qty v i=1).
Proof.
 intro H. induction xs as [|i xs [ys [E G]]].
 - exists []. split;[auto|]. cbn. tauto.
 - destruct (lt_dec i n) as [I|I].
   + destruct (H _ I) as [j [J T]]. exists (j::ys). split;[cbn;lia|].
     intros u v x y U V B k [F|F] K.
     * subst k. specialize (B j (or_introl eq_refl) J).
       destruct T as [P|P];pose proof (P _ _ U);pose proof (P _ _ V);tauto.
     * apply (G u v x y U V);auto. intros z Z. apply B;now right.
   + exists ys. split;[cbn;lia|]. intros u v x y U V B k [F|F] K;
        [lia|exact (G u v x y U V B k F K)].
Qed.
Theorem list_move n m P Q R q : Carries n m P Q R -> fixed n P q -> fixed m Q q.
Proof.
 intros [H [A B]] [xs [D F]].
 destruct (panel _ _ _ xs H) as [ys [E G]]. exists ys. split;[lia|].
 intros x y X Y L. destruct (A x X) as [u [U I]], (A y Y) as [v [V J]].
 apply (B u v x y I J). apply (F u v U V). exact (G u v x y I J L).
Qed.

Theorem full_fixed n : n mod 2=1 -> forall q,(fixed n (Legal n) q <-> n<=q).
Proof.
 intros O q. par n. split.
 - intros [xs [D F]]. assert (A:incl (seq 0 n) xs).
   { intros i I. apply in_seq in I. destruct (in_dec Nat.eq_dec i xs) as [yes|no];[assumption|].
     exfalso. destruct (Nat.eq_dec i 0).
     - subst i.
       assert (L:Legal n (mk 0 1)) by (unfold Legal;cbn;lia).
       assert (R:Legal n (mk 1 n)) by (unfold Legal;cbn;lia).
       assert (C:repair (mk 0 1)=repair (mk 1 n)).
       { apply F;auto. intros j J T. assert (j<>0) by congruence.
         assert (EQ:qty (mk 0 1) j=qty (mk 1 n) j).
         { apply phase_eq;[cbn;lia|cbn;lia|].
           unfold phase. cbn [cut bit]. destruct (Nat.ltb_spec j 1),(Nat.ltb_spec j n);lia. }
         rewrite EQ;reflexivity. }
       unfold repair in C. cbn [bit cut] in C. par (0+1-1);par (1+n-1);lia.
     - assert (L:Legal n (mk 0 i)) by (unfold Legal;cbn;lia).
       assert (R:Legal n (mk 0 (S i))) by (unfold Legal;cbn;lia).
       assert (C:repair (mk 0 i)=repair (mk 0 (S i))).
       { apply F;auto. intros j J T. assert (j<>i) by congruence.
         assert (EQ:qty (mk 0 i) j=qty (mk 0 (S i)) j).
         { apply phase_eq;[cbn;lia|cbn;lia|].
           unfold phase. cbn [cut bit]. destruct (Nat.ltb_spec j i),(Nat.ltb_spec j (S i));lia. }
         rewrite EQ;reflexivity. }
       unfold repair in C. cbn [bit cut] in C. par (0+i-1);par (0+S i-1);lia. }
   pose proof (NoDup_incl_length (seq_NoDup n 0) A) as E. rewrite length_seq in E;lia.
 - intro D. exists (seq 0 n). split;[rewrite length_seq;auto|].
   intros u v U V E.
   assert (equal:forall i,i<n->qty u i=qty v i).
   { intros i I. pose proof (binary u i). pose proof (binary v i).
     specialize (E i ltac:(apply in_seq;lia) I);lia. }
   destruct u as [b p],v as [c r]. unfold Legal in U,V. cbn [bit cut] in U,V.
   assert (b=c).
   { pose proof (proj1 (phase_eq (mk b p) (mk c r) 0 ltac:(cbn;lia) ltac:(cbn;lia)) (equal 0 ltac:(lia))) as H.
     unfold phase in H;cbn [bit cut] in H. destruct (Nat.ltb_spec 0 p),(Nat.ltb_spec 0 r);lia. }
   subst c. destruct (Nat.lt_trichotomy p r) as [L|[L|L]];[|subst;auto|].
   + pose proof (proj1 (phase_eq (mk b p) (mk b r) p ltac:(cbn;lia) ltac:(cbn;lia)) (equal p ltac:(lia))) as H.
     unfold phase in H;cbn [bit cut] in H. destruct (Nat.ltb_spec p p),(Nat.ltb_spec p r);lia.
   + pose proof (proj1 (phase_eq (mk b p) (mk b r) r ltac:(cbn;lia) ltac:(cbn;lia)) (equal r ltac:(lia))) as H.
     unfold phase in H;cbn [bit cut] in H. destruct (Nat.ltb_spec r p),(Nat.ltb_spec r r);lia.
Qed.
