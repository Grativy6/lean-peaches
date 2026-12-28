From Stdlib Require Import Arith PeanoNat List Bool Lia.
Require Import TwoEndorsements Source17 Footprints HeldRecords FewRecords.
Import ListNotations.

Definition leaves n := seq 3 (S n).
Definition base n : graph := fun a=>match a with
  | 0=>via 3 (seq 4 n)
  | 1=>via 2 []
  | _=>root
  end.
Definition diverted n i : graph := fun x=>if Nat.eq_dec x i then via 1 [] else base n x.

Lemma big n i (m:In i (leaves n)) : 3<=i.
Proof. unfold leaves in m;apply in_seq in m;lia. Qed.

Lemma few g a (k:known (g a)=true) (ends:forall y, In y (parents (g a)) -> g y=root) :
    closed g a /\ forall y,reaches g a y -> y=a \/ In y (parents (g a)).
Proof.
  split.
  - exists 2. apply finished.
    change (known (g a) && forallb (done g 1) (parents (g a))=true).
    rewrite andb_true_iff,forallb_forall. split;[exact k|].
    intros y e. cbn [done]. now rewrite (ends y e).
  - intros y [l p]. inversion p as [|x u z s e t];subst;[auto|].
    inversion t as [|v b w d m q];subst;[auto|].
    rewrite (ends _ e) in m;contradiction.
Qed.

Lemma source n i (m:In i (leaves n)) : base n i=root.
Proof. pose proof (big _ _ m). destruct i as [|[|i]];[lia|lia|reflexivity]. Qed.

Theorem clean n : tells (base n) true 0 1 accepted.
Proof.
  assert (left:forall z,In z (parents (base n 0)) -> base n z=root) by (apply source).
  assert (right:forall z,In z (parents (base n 1)) -> base n z=root).
  { intros z [<-|[]];reflexivity. }
  destruct (few (base n) 0 eq_refl left) as [a x].
  destruct (few (base n) 1 eq_refl right) as [b y].
  split;[reflexivity|]. split;[|auto].
  intros [z [p q]]. specialize (y z q). cbn in y.
  destruct (x z p) as [e|m];[lia|pose proof (big n z m);lia].
Qed.

Theorem two n i (h:In i (leaves n)) : least (diverted n i) true 0 1 refused 2.
Proof.
  pose proof (big _ _ h) as hi.
  assert (l:parents (diverted n i 0)=leaves n) by
    (unfold diverted;destruct (Nat.eq_dec 0 i);[lia|reflexivity]).
  assert (r:parents (diverted n i 1)=[2]) by
    (unfold diverted;destruct (Nat.eq_dec 1 i);[lia|reflexivity]).
  assert (e:In i (parents (diverted n i 0))) by (now rewrite l).
  assert (f:In 1 (parents (diverted n i i))) by
    (unfold diverted;destruct (Nat.eq_dec i i);[now left|lia]).
  intro k. rewrite cheap. split.
  - intros [eq|[z [u [v [p [q cap]]]]]];[discriminate|].
    destruct (le_dec k 1);[|lia].
    assert (s:short (diverted n i) 0 1 1) by (exists z,u,v;split;[assumption|split;[assumption|lia]]).
    pose proof (adjacent _ _ _ s) as far. rewrite l,r in far.
    destruct far as [bad|[mem|mem]];[lia|pose proof (big _ _ mem);lia|cbn in mem;lia].
  - intro h2. right;exists 1,[0;i],[].
    split;[exact (hop e (hop f (here 1)))|]. split;[apply here|exact h2].
Qed.

Inductive reader :=
  | stop (answer:Result)
  | ask (x:nat) (next:entry -> reader).

Fixpoint play (g:graph) (t:reader) : Result :=
  match t with stop v=>v | ask x next=>play g (next (g x)) end.
Fixpoint trace (g:graph) (t:reader) : list nat :=
  match t with stop _=>[] | ask x next=>x::trace g (next (g x)) end.

Definition solves n t :=
  play (base n) t = accepted /\ forall i,In i (leaves n) -> play (diverted n i) t = refused.

Lemma unseen g h t k (hold:agrees g h (firstn k (trace g t)))
    (diff:play g t<>play h t) : k<length (trace h t).
Proof.
  revert k hold. induction t as [a|x next ih];intros k hold;[contradiction|].
  destruct k as [|k];[cbn;lia|].
  cbn [trace firstn] in hold. pose proof (hold x (in_eq _ _)) as eq.
  cbn [play] in diff. rewrite <-eq in diff.
  cbn [trace]. rewrite <-eq. cbn [length]. apply (proj1 (Nat.succ_lt_mono _ _)).
  apply ih;[exact diff|intros z m;apply hold;now right].
Qed.

Lemma omitted (xs ys:list nat) : incl xs ys \/ exists i,In i xs /\ ~In i ys.
Proof.
  induction xs as [|x xs ih];[left;intros i []|].
  destruct ih as [s|[i [m h]]].
  - destruct (in_dec Nat.eq_dec x ys) as [ok|bad].
    + left;intros j [<-|t];[assumption|apply s,t].
    + right;exists x;auto using in_eq.
  - right;exists i;auto using in_cons.
Qed.

Theorem lower n t (ok:solves n t) :
    exists i,In i (leaves n) /\ n+1<=length (trace (diverted n i) t).
Proof.
  set (xs:=firstn n (trace (base n) t)).
  destruct (omitted (leaves n) xs) as [sub|[i [m ne]]].
  - unfold leaves in sub. pose proof (NoDup_incl_length (seq_NoDup _ _) sub) as p.
    rewrite length_seq in p. unfold xs in p. pose proof (firstn_le_length n (trace (base n) t));lia.
  - exists i;split;[assumption|]. rewrite Nat.add_comm. apply (unseen (base n)).
    + intros x k. unfold diverted. destruct (Nat.eq_dec x i);[subst;contradiction|reflexivity].
    + rewrite (proj1 ok),(proj2 ok _ m);discriminate.
Qed.

Fixpoint scan xs := match xs with
  | []=>stop accepted
  | x::l=>ask x (fun e=>match e with root=>scan l | _=>stop refused end)
  end.
Lemma limit g xs : length (trace g (scan xs))<=length xs.
Proof. induction xs as [|x s ih];[reflexivity|]. cbn. destruct (g x);cbn;lia. Qed.
Lemma clear g xs (h:forall i,In i xs -> g i=root) : play g (scan xs)=accepted.
Proof.
  induction xs as [|x s ih];[reflexivity|]. cbn. rewrite (h _ (in_eq _ _)).
  apply ih. intros y m;apply h;now right.
Qed.
Lemma found g xs i (m:In i xs) (bad:g i<>root) : play g (scan xs)=refused.
Proof.
  induction xs as [|x s ih];[contradiction|]. cbn. destruct (g x) eqn:e;try reflexivity.
  apply ih. destruct m;[subst;contradiction|assumption].
Qed.

Theorem upper n : solves n (scan (leaves n)) /\
    forall g,length (trace g (scan (leaves n)))<=n+1.
Proof.
  split.
  - split;[apply clear,source|].
    intros i m;apply (found _ _ _ m). unfold diverted. destruct (Nat.eq_dec i i);congruence.
  - intro g. pose proof (limit g (leaves n)) as q. unfold leaves in *. rewrite length_seq in q. lia.
Qed.
