From Stdlib Require Import List Arith Bool Lia.
Require Import CutMenus Score10 Prune10 Scale10.
Import ListNotations.

Definition blocks q a b c d r s :=
  let xs:=[0;a;c;r;s;b;d] in
    trio q xs c (a+r) (b+s) /\ trio q xs a (c+s) (d+r).
Definition support (w:nat->nat) xs := forall x,In x xs -> exists k,k<10 /\ w k=x.

Lemma avail q w h xs : passes q w h -> support w xs ->
  forall i j,i<>j -> apart q xs (amount w h i) (amount w h j).
Proof.
  intros ok m i j e x a y b z.
  destruct (m x a) as [u [p <-]], (m y b) as [v [d <-]].
  exact (e (ok i j u v p d z)).
Qed.

Lemma stage q w h xs : passes q w h -> support w xs ->
   trio q xs (amount w h A) (amount w h B) (amount w h C).
Proof.
  intros ok m. unfold trio. repeat split;apply (avail _ _ _ _ ok m);discriminate.
Qed.

Lemma first_mem w : w 1=0 -> support w [0;w 2;w 8;w 7;w 5;w 4;w 6].
Proof. intro e. intros x [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]].
    all:first [exists 1;split;[lia|exact e] | eexists;split;[shelve|reflexivity]].
    Unshelve. all:lia.
Qed.

Lemma second_mem w : w 1=0 -> support w [0;w 4;w 6;w 3;w 9;w 8;w 2].
Proof. intro e. intros x [<- | [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]].
    all:first [exists 1;split;[lia|exact e] | eexists;split;[shelve|reflexivity]].
    Unshelve. all:lia.
Qed.

Lemma restrict q xs ys i j : apart q xs i j -> incl ys xs -> apart q ys i j.
Proof. intros h m a x b y. exact (h _ (m _ x) _ (m _ y)). Qed.
Lemma survives q a b c d r s : blocks q a b c d r s ->
   stepR q a c r=true /\ stepS q a c r s=true /\
   stepB q a c r s b=true /\ stepD q a c r s b d=true.
Proof.
  set (l:=[0;a;c;r;s;b;d]).
  assert (x:incl [0;a;c;r] l) by (unfold l,incl;cbn [In];tauto).
  assert (y:incl [0;a;c;r;s] l) by (unfold l,incl;cbn [In];tauto).
  assert (z:incl [0;a;c;r;s;b] l) by (unfold l,incl;cbn [In];tauto).
  intros [m n]. destruct m as [f [g j]],n as [p [k t]].
  split;[apply pair_ok;exact (restrict _ _ _ _ _ f x)|].
  split.
  - unfold stepS. rewrite (pair_ok _ _ _ _ (restrict _ _ _ _ _ f y)).
    exact (pair_ok _ _ _ _ (restrict _ _ _ _ _ p y)).
  - split.
    + assert (b0:trio q [0;a;c;r;s;b] c (a+r) (b+s)).
      { exact (conj (restrict _ _ _ _ _ f z) (conj (restrict _ _ _ _ _ g z) (restrict _ _ _ _ _ j z))). }
      unfold stepB. rewrite (triple_ok _ _ _ _ _ b0).
      exact (pair_ok _ _ _ _ (restrict _ _ _ _ _ p z)).
    + unfold stepD. rewrite (triple_ok _ _ _ _ _ (conj f (conj g j))).
      exact (triple_ok _ _ _ _ _ (conj p (conj k t))).
Qed.

Theorem detected_on q w : passes q w 2 -> passes q w 4 -> passes q w 8 ->
   (19<=q -> passes q w 6) -> w 1=0 -> (forall k,w k<q) -> attempt q (w 2)=true.
Proof.
  intros h2 h4 h8 h6 e cap.
  pose proof (stage _ _ _ _ h2 (first_mem _ e)) as x.
  pose proof (stage _ _ _ _ h8 (first_mem _ e)) as y.
  pose proof (stage _ _ _ _ h4 (second_mem _ e)) as z.
  cbn [amount] in x,y,z. rewrite e in x,y,z.
  destruct (survives q (w 2) (w 4) (w 8) (w 6) (w 7) (w 5) (conj x y)) as [r [s [f g]]].
  assert (u:stepR q (w 4) (w 6) (w 3)=true).
  { apply pair_ok. refine (restrict _ _ _ _ _ (proj1 z) _). unfold incl;cbn [In];tauto. }
  assert (endok:finalStep q (w 2) (w 4) (w 8) (w 6) (w 3) (w 9)=true).
  { unfold finalStep. destruct (Nat.ltb_spec q 19) as [l|l].
    - exact (triple_ok _ _ _ _ _ z).
    - pose proof (stage _ _ _ _ (h6 l) (second_mem _ e)) as a.
      cbn [amount] in a. rewrite e in a.
      destruct (survives q (w 4) (w 8) (w 6) (w 2) (w 3) (w 9) (conj z a)) as [_ [v [_ t]]].
      now rewrite v,t. }
  assert (m:forall k,In (w k) (seq 0 q)).
  { intro k. specialize (cap k). apply in_seq;lia. }
  unfold attempt. cbn zeta.
  apply existsb_exists. exists (w 8). split;[apply m|].
  apply existsb_exists. exists (w 7). split;[apply m|]. rewrite r.
  apply existsb_exists. exists (w 5). split;[apply m|]. rewrite s.
  apply existsb_exists. exists (w 4). split;[apply m|]. rewrite f.
  apply existsb_exists. exists (w 6). split;[apply m|]. rewrite g.
  unfold otherPair. cbn zeta. apply existsb_exists. exists (w 3). split;[apply m|].
  rewrite u. apply existsb_exists. exists (w 9). split;[apply m|].
  exact endok.
Qed.

Theorem detected q w : safe q w -> w 1=0 -> (forall k,w k<q) -> attempt q (w 2)=true.
Proof.
  intro h. exact (detected_on q w (h 2 ltac:(unfold phase;lia))
    (h 4 ltac:(unfold phase;lia)) (h 8 ltac:(unfold phase;lia))
    (fun _=>h 6 ltac:(unfold phase;lia))).
Qed.
