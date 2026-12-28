(* Both readers. Output a count at any later depth, including in the tail. *)
From Stdlib Require Import List Arith Lia Bool PeanoNat ZArith.
Require Import OrbitCounts SignalTable.
Import ListNotations.
Open Scope nat_scope.

(* Work through the verified tables even when both arguments are numerals. *)
Local Opaque OrbitCounts.seen.
Definition Code := nat->nat->nat.
Definition Info := nat->nat.
Definition known : Info := fun k=>k.
Definition hidden : Info := fun _=>0.
Definition answers (u:Info) (f:Code) :=
  exists g:nat->nat->nat->nat->nat, forall k,seven k -> forall b j,
  g (u k) (seen k b) (f k b) j=seen k (b+j).
Definition different (u:Info) (f:Code) (x y:point) :=
  u (fst x)=u (fst y) -> f (fst x) (snd x) <> f (fst y) (snd y).
Definition protects u f :=
  (forall x y,In (x,y) wires -> different u f x y) /\
  (forall b,12<=b -> different u f (14,b) (46,1)).

Lemma necessary u f : answers u f -> protects u f.
Proof.
  intros [g G]. split.
  - intros x y E I N.
    destruct (edge _ _ E) as [K [_ [T [_ [S [j J]]]]]].
    apply J. rewrite <-(G _ K),<-(G _ T),I,N,S. easy.
  - intros b L I N. destruct (tail b L) as [H U]. cbn [fst snd] in I,N.
    apply U.
    assert (C : seven 14) by (right;left;reflexivity).
    assert (D : seven 46) by (do 4 right;left;reflexivity).
    refine (eq_trans (eq_sym (G 14 C b 1)) (eq_trans _ (G 46 D 1 1))).
    rewrite I,N,H;easy.
Qed.
Lemma reset x : early (stop x) -> stop x=x.
Proof. destruct x;unfold early,stop;cbn [fst snd];intro D;f_equal;lia. Qed.
Lemma avoid u f x y : protects u f -> In (stop x,stop y) wires -> different u f x y.
Proof.
  intros [P _] A. destruct (edge _ _ A) as [_ [L [_ [M _]]]].
  rewrite (reset _ L),(reset _ M) in A;auto.
Qed.
Lemma border u f x y : protects u f ->
   stop x=(14,12) -> stop y=(46,1) -> different u f x y.
Proof.
  intros [_ T]. destruct x as [k i],y as [l j].
  unfold stop. cbn [fst snd]. intros E F. injection E as E A. injection F as F B.
  subst k l. change (Nat.min i 12=12) in A. change (Nat.min j 12=1) in B.
  replace j with 1 by lia. apply T;lia.
Qed.
Lemma unique u f k b l a :
   protects u f -> seven k -> seven l -> u k=u l -> seen k b=seen l a -> f k b=f l a ->
   stop (k,b)=stop (l,a).
Proof.
  intros P K L I E F. apply (f_equal Z.of_nat) in E. rewrite (knows _ _ K),(knows _ _ L) in E.
  destruct (alternatives (stop (k,b)) (stop (l,a)) (conj K (Nat.le_min_r b (cut k))) (conj L (Nat.le_min_r a (cut l))) E)
     as [Y|[R|[R|[[A B]|[A B]]]]];[easy| | | | ];exfalso.
  - exact (avoid _ _ _ _ P R I F).
  - exact (avoid _ _ _ _ P R (eq_sym I) (eq_sym F)).
  - exact (border _ _ _ _ P A B I F).
  - exact (border _ _ _ _ P A B (eq_sym I) (eq_sym F)).
Qed.

Definition fits (u:Info) (f:Code) r t a (x:point) :=
  (Nat.ltb (snd x) (cut (fst x)) && Nat.eqb (u (fst x)) r &&
   Nat.eqb (seen (fst x) (snd x)) t && Nat.eqb (f (fst x) (snd x)) a)%bool.
Definition decode u f r t a j :=
  match find (fits u f r t a) records with Some (k,b)=>seen k (b+j) | None=>t end.
Lemma sufficient u f : protects u f -> answers u f.
Proof.
  intro P. exists (decode u f). intros k K b j. unfold decode.
  destruct (find _ _) as [[t a]|] eqn:E.
  - apply find_some in E as [M H]. apply member in M as [T _].
    unfold fits in H. cbn [fst snd] in H,T. rewrite !Bool.andb_true_iff,!Nat.eqb_eq,Nat.ltb_lt in H.
    destruct H as [[[A B] C] D]. pose proof (unique _ _ _ _ _ _ P T K B C D) as F.
    unfold stop in F;cbn [fst snd] in F. injection F as X Y. subst t.
    assert (a=b) by lia;now subst.
  - apply Nat2Z.inj. rewrite ! (at_depth _ K).
    destruct (le_dec (cut k) b);[f_equal;lia|].
    assert (U : In (k,b) records) by (apply member;split;[exact K|cbn [fst snd];lia]).
    pose proof (find_none _ _ E _ U) as X.
    unfold fits in X;cbn [fst snd] in X. rewrite !Nat.eqb_refl in X.
    destruct (Nat.ltb_spec b (cut k));easy || lia.
Qed.
Theorem criterion u f : answers u f <-> protects u f.
Proof. split;[apply necessary|apply sufficient]. Qed.
Definition clash (u:Info) (f:Code) (e:point*point) :=
   (negb (Nat.eqb (u (fst (fst e))) (u (fst (snd e)))) ||
    negb (Nat.eqb (f (fst (fst e)) (snd (fst e))) (f (fst (snd e)) (snd (snd e)))))%bool.
Definition verify u f := forallb (clash u f) wires.
Lemma good u f : verify u f=true ->
    (forall b,12<=b -> different u f (14,b) (46,1)) -> answers u f.
Proof.
  unfold verify. rewrite forallb_forall. intros V T. apply sufficient;split;[|exact T].
  intros x y W. specialize (V (x,y) W). unfold clash in V;cbn [fst snd] in V.
  rewrite Bool.orb_true_iff,!Bool.negb_true_iff,!Nat.eqb_neq in V. unfold different;tauto.
Qed.
Lemma direct f : verify known f=true -> answers known f.
Proof. intro V;apply good;[exact V|]. intros b _ N. discriminate. Qed.
