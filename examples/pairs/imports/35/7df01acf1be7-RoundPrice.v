From Stdlib Require Import Arith PeanoNat Lia.

Definition Row := nat -> nat.
Definition Table := nat -> Row.
Fixpoint bill n (p:Row) :=
  match n with 0 => 0 | S t => bill t p + p t end.
Definition load (a:Table) t j := bill t (fun i => a i j).

Definition price n u k (p:Row) :=
  (forall i, i<n -> p i<=u) /\ bill n p<=k*u.
Definition serves n u k (p:Row) (a:Table) :=
  (forall i, i<n -> forall j, j<u -> a i j<=1) /\
  (forall i, i<n -> bill u (a i)=p i) /\
  (forall j, j<u -> load a n j<=k).
Definition evenAt n u (p:Row) (a:Table) :=
  forall t, t<=n -> forall j, j<u ->
    u*load a t j<bill t p+u /\ bill t p<u*load a t j+u.

Definition tickets u (p:Row) i j :=
  (bill (S i) p + j)/u - (bill i p + j)/u.

Lemma sum_le n p q (h:forall i, i<n -> p i<=q i) : bill n p<=bill n q.
Proof.
  induction n; [cbn;lia|].
  cbn [bill]. specialize (IHn ltac:(intros;apply h;lia)).
  specialize (h n ltac:(lia));lia.
Qed.

Lemma sum_eq n p q (h:forall i, i<n -> p i=q i) : bill n p=bill n q.
Proof.
  apply Nat.le_antisymm; apply sum_le; intros i hi; specialize (h i hi);lia.
Qed.

Lemma sum_add n p q : bill n (fun i=>p i+q i)=bill n p+bill n q.
Proof. induction n; cbn [bill];lia. Qed.

Lemma sum_fixed n c : bill n (fun _ => c)=c*n.
Proof. induction n;cbn [bill];nia. Qed.

Lemma transpose n u (a:Table) :
    bill n (fun i=>bill u (a i))=bill u (load a n).
Proof.
  induction n.
  - change (0=bill u (fun _=>0)). rewrite sum_fixed. reflexivity.
  - cbn [bill]. rewrite IHn. unfold load. cbn [bill]. rewrite sum_add. reflexivity.
Qed.

(* A row may need fewer slots than the number of recorded incidences. *)
Lemma covered n u k p (a:Table)
    (bits:forall i, i<n -> forall j, j<u -> a i j<=1)
    (enough:forall i, i<n -> p i<=bill u (a i))
    (cap:forall j, j<u -> load a n j<=k) : price n u k p.
Proof.
  split.
  - intros i hi. eapply Nat.le_trans; [apply enough;assumption|].
    pose proof (sum_le u (a i) (fun _=>1) (bits i hi)) as left.
    rewrite sum_fixed in left;lia.
  - eapply Nat.le_trans; [exact (sum_le n p (fun i=>bill u (a i)) enough)|].
    rewrite transpose. rewrite <- (sum_fixed u k). apply sum_le;exact cap.
Qed.

Theorem lower n u k p a (h:serves n u k p a) : price n u k p.
Proof.
  destruct h as [bits [rows cap]].
  exact (covered n u k p a bits ltac:(intros i hi;rewrite rows by assumption;lia) cap).
Qed.

Lemma rotate n (f:Row) :
    bill n (fun i=>f (S i))+f 0=bill n f+f n.
Proof. induction n;cbn [bill];lia. Qed.

Lemma jump x u (hu:0<u) : (x+u)/u=x/u+1.
Proof. pose proof (Nat.div_add x 1 u ltac:(lia)). rewrite Nat.mul_1_l in H;exact H. Qed.

Lemma circle u q (hu:0<u) : bill u (fun j=>(q+j)/u)=q.
Proof.
  induction q.
  - transitivity (bill u (fun _=>0)).
    + apply sum_eq. intros j hj. apply Nat.div_small. lia.
    + rewrite sum_fixed; lia.
  - pose proof (rotate u (fun j=>(q+j)/u)) as h.
    cbv beta in h. rewrite jump in h by assumption. rewrite Nat.add_0_r in h.
    replace (bill u (fun j=>(S q+j)/u)) with (bill u (fun j=>(q+S j)/u)).
    + lia.
    + apply sum_eq. intros i _. replace (q+S i) with (S q+i) by lia. reflexivity.
Qed.

Lemma load_rule u p t j (hj:j<u) :
    load (tickets u p) t j=(bill t p+j)/u.
Proof.
  unfold load. induction t.
  - cbn [bill]. symmetry. apply Nat.div_small;lia.
  - cbn [bill]. rewrite IHt. unfold tickets. cbn [bill].
    pose proof (Nat.Div0.div_le_mono (bill t p+j) (bill t p+p t+j) u ltac:(lia)).
    lia.
Qed.

Theorem balanced n u p : evenAt n u p (tickets u p).
Proof.
  intros t _ j hj. rewrite load_rule by assumption.
  pose proof (Nat.div_mod (bill t p+j) u ltac:(lia)).
  pose proof (Nat.mod_upper_bound (bill t p+j) u ltac:(lia)). lia.
Qed.

Theorem upper n u k p (h:price n u k p) : serves n u k p (tickets u p).
Proof.
  destruct h as [rows cap]. split;[|split].
  - intros i hi j hj. specialize (rows i hi).
    pose proof (Nat.Div0.div_le_mono (bill (S i) p+j) (bill i p+j+u) u
      ltac:(cbn [bill];lia)) as bound.
    rewrite jump in bound by lia. unfold tickets. lia.
  - intros i hi. destruct (Nat.eq_dec u 0) as [nil|pos].
    + subst u. specialize (rows i hi);cbn;lia.
    + assert (eq:bill u (fun j=>(bill (S i) p+j)/u) =
        bill u (fun j=>(bill i p+j)/u+tickets u p i j)).
      { apply sum_eq. intros j _. unfold tickets.
        pose proof (Nat.Div0.div_le_mono (bill i p+j) (bill (S i) p+j) u
          ltac:(cbn [bill];lia)). lia. }
      rewrite sum_add,!circle in eq by lia. cbn [bill] in eq. lia.
  - intros j hj. rewrite load_rule by assumption.
    pose proof (Nat.div_mod (bill n p+j) u ltac:(lia)). nia.
Qed.

Definition share u (a:Table) i j :=
  exists x, x<u /\ a i x=1 /\ a j x=1.

Definition clash n u k p a b :=
  serves n u k p a /\ serves n u k p b /\ evenAt n u p a /\ evenAt n u p b /\
  (forall x, x<u -> load a n x=load b n x) /\
  exists i j, i<j /\ j<n /\ share u a i j /\ ~share u b i j.

Lemma bill_mono n m p (up:n<=m) : bill n p<=bill m p.
Proof. induction up;[lia|cbn [bill];lia]. Qed.

Theorem floor_of_clash n u k p a b (bad:clash n u k p a b) :
    2<=u /\ 2<=k /\ u<bill n p.
Proof.
  destruct bad as [[_ [arows cols]] [[_ [brows _]] [even [_ [_ witness]]]]].
  destruct witness as [i [j [lt [top [[x [hx [one two]]] miss]]]]].
  assert (hu:2<=u).
  { destruct (Nat.eq_dec u 1) as [eq|ne]; [|lia].
    exfalso. subst u. apply miss. exists 0.
    assert (eq:x=0) by lia. subst x.
    specialize (arows i) as io. specialize (arows j) as jo.
    specialize (brows i) as ib. specialize (brows j) as jb.
    cbn [bill] in io,jo,ib,jb. lia. }
  assert (twice:2<=load a n x).
  { unfold load. pose proof (bill_mono (S i) j (fun r=>a r x) lt) as left.
    pose proof (bill_mono (S j) n (fun r=>a r x) top) as right.
    cbn [bill] in left,right;lia. }
  specialize (cols x hx). specialize (even n ltac:(lia) x hx).
  pose proof (Nat.mul_le_mono_l 2 (load a n x) u twice). lia.
Qed.

Definition turn (e:bool) j :=
  if e then match j with 0=>1|1=>0|S(S i)=>S(S i) end else j.
Definition pick x y := if Nat.eq_dec x y then 1 else 0.
Definition play e u i j :=
  if lt_dec i u then pick i (turn e j) else pick j 0.

Lemma pick_sum n x :
    bill n (fun j=>pick j x)=if lt_dec x n then 1 else 0.
Proof.
  induction n; cbn [bill].
  - destruct (lt_dec x 0);lia.
  - rewrite IHn. unfold pick. destruct (Nat.eq_dec n x);
      destruct (lt_dec x n);destruct (lt_dec x (S n));lia.
Qed.

Lemma stays e u j (hu:2<=u) (hj:j<u) : turn e j<u.
Proof. destruct e,j as [|[|j]];cbn [turn]; lia. Qed.

Lemma reverse e i j : pick i (turn e j)=pick j (turn e i).
Proof.
  unfold pick. destruct (Nat.eq_dec i (turn e j));destruct (Nat.eq_dec j (turn e i));
  destruct e,i as [|[|i]],j as [|[|j]];cbn [turn] in *;lia.
Qed.

Lemma before e u t j (ht:t<=u) :
    load (play e u) t j = if lt_dec (turn e j) t then 1 else 0.
Proof.
  rewrite <- pick_sum. apply sum_eq. intros i hi.
  unfold play. destruct (lt_dec i u); [reflexivity|lia].
Qed.

Lemma finish e u j (hu:2<=u) (hj:j<u) :
    load (play e u) (S u) j = 1 + pick j 0.
Proof.
  pose proof (before e u u j ltac:(lia)) as h.
  unfold load in *. cbn [bill]. rewrite h.
  destruct (lt_dec (turn e j) u); [|pose proof (stays e u j hu hj);lia].
  unfold play at 1. destruct (lt_dec u u); [lia|reflexivity].
Qed.

Lemma play_ok e u k (hu:2<=u) (hk:2<=k) :
    serves (S u) u k (fun _=>1) (play e u) /\
    evenAt (S u) u (fun _=>1) (play e u).
Proof.
  split; [split;[|split]|].
  - intros i _ j _. unfold play,pick. destruct (lt_dec i u);
      destruct (Nat.eq_dec i (turn e j)); destruct (Nat.eq_dec j 0);lia.
  - intros i hi. unfold play. destruct (lt_dec i u) as [early|last].
    + transitivity (bill u (fun j=>pick j (turn e i))).
      * apply sum_eq. intros j _. apply reverse.
      * rewrite pick_sum. pose proof (stays e u i hu early).
        destruct (lt_dec (turn e i) u);lia.
    + rewrite pick_sum. destruct (lt_dec 0 u);lia.
  - intros j hj. rewrite finish by assumption. unfold pick. destruct (Nat.eq_dec j 0);lia.
  - intros t ht j hj. rewrite sum_fixed. destruct (Nat.eq_dec t (S u)) as [eq|prior].
    + subst t. rewrite finish by assumption. unfold pick. destruct (Nat.eq_dec j 0);nia.
    + rewrite before by lia. pose proof (stays e u j hu hj).
      destruct (lt_dec (turn e j) t);nia.
Qed.

Theorem first_clash u k (hu:2<=u) (hk:2<=k) :
    clash (S u) u k (fun _=>1) (play false u) (play true u).
Proof.
  destruct (play_ok false u k hu hk) as [a b].
  destruct (play_ok true u k hu hk) as [c d].
  unfold clash. refine (conj a (conj c (conj b (conj d (conj _ _))))).
  - intros x hx. rewrite !finish by assumption. reflexivity.
  - exists 0,u. split; [lia|]. split; [lia|]. split.
    + exists 0. unfold play. destruct (lt_dec 0 u);destruct (lt_dec u u);cbn;lia.
    + intros [x [hx [start done]]]. unfold play in *.
      destruct (lt_dec 0 u);destruct (lt_dec u u);try lia.
      unfold pick in done. destruct (Nat.eq_dec x 0); [subst x;cbn in start;lia|lia].
Qed.
