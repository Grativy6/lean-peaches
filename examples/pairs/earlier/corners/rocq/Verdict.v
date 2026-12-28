From Stdlib Require Import Arith Bool Lia.
Record Log := log { yes : nat -> nat; no : nat -> nat }.
Fixpoint total (n:nat)(f:nat->nat) : nat :=
  match n with O => O | S m => total m f + f m end.
Lemma point n i f : i<n -> f i <= total n f.
Proof. induction n; cbn; intro; try lia. destruct (Nat.eq_dec i n) as [E|E]; [subst; lia|]. specialize (IHn ltac:(lia)); lia. Qed.
Lemma mono n f g : (forall j, j<n -> f j<=g j) -> total n f<=total n g.
Proof. induction n; cbn; auto. intros H. apply Nat.add_le_mono; [apply IHn; intros|]; apply H; lia. Qed.
Lemma same n f g : (forall j, j<n -> f j=g j) -> total n f=total n g.
Proof. intros H. apply Nat.le_antisymm; apply mono; intros; rewrite H by assumption; auto. Qed.
Lemma none_cost n : total n (fun _=>0)=0.
Proof. induction n; cbn; lia. Qed.
Lemma single n i f :
  total n (fun j=>if j =? i then f j else 0) = if i <? n then f i else 0.
Proof.
 induction n; cbn [total]; [destruct i; reflexivity|].
 rewrite IHn. destruct (n =? i) eqn:E, (i <? n) eqn:H, (i <? S n) eqn:J;
  first [apply Nat.eqb_eq in E | apply Nat.eqb_neq in E];
  first [apply Nat.ltb_lt in H | apply Nat.ltb_ge in H];
  first [apply Nat.ltb_lt in J | apply Nat.ltb_ge in J]; subst; lia.
Qed.
Definition Fits n a b s (w:nat->bool) :=
  total n (fun j=>if w j then no s j else 0)<=a /\
  total n (fun j=>if w j then 0 else yes s j)<=b.
Definition Able n (w:nat->bool) := forall i, i<n -> w i=true.
Definition Coherent n a b s := exists w, Fits n a b s w.
Definition Covered n b s := forall i, i<n -> b<yes s i.
Definition Both n a b s :=
  (exists w, Fits n a b s w /\ Able n w) /\ (exists w, Fits n a b s w /\ ~Able n w).

Lemma perfect n a b s : total n (no s)<=a -> Fits n a b s (fun _=>true).
Proof. unfold Fits; cbn. rewrite none_cost. auto with arith. Qed.
Lemma able_bound n a b s w : Fits n a b s w -> Able n w -> total n (no s)<=a.
Proof.
 intros [A B] F. eapply Nat.le_trans; [|exact A]. apply mono.
 intros j H; rewrite F by auto; auto.
Qed.
Lemma forced n a b s w : Covered n b s -> Fits n a b s w -> Able n w.
Proof.
 intros C [_ P] j J. specialize (C j J).
 pose proof (Nat.le_trans _ _ _ (point n j (fun i=>if w i then 0 else yes s i) J) P) as D.
 destruct (w j); [reflexivity|lia].
Qed.
Lemma rival n a b s i : i<n -> total n (no s)<=a -> yes s i<=b ->
  exists w, Fits n a b s w /\ ~Able n w.
Proof.
 intros I A P. exists (fun j=>negb (j =? i)). split; [split|].
 - eapply Nat.le_trans; [|exact A]. apply mono. intros j _. destruct (j =? i); cbn; lia.
 - erewrite same with (g:=fun j=>if j =? i then yes s j else 0).
   + rewrite single. destruct (i <? n); lia.
   + intros j _. destruct (j =? i); reflexivity.
 - intro F. specialize (F i I). cbn in F. rewrite Nat.eqb_refl in F. discriminate.
Qed.

Record Audience := hear { silent : bool; pitch : bool }.
Record Ballots := ballots { leftVote : option bool; rightVote : option bool }.
Definition Won x := negb (silent x) && pitch x.
Definition agrees (o:option bool) v := o=None \/ o=Some v.
Definition Accepts r x := agrees (leftVote r) (silent x) /\ agrees (rightVote r) (pitch x).
Definition SettlesVote r := leftVote r=Some true \/ rightVote r=Some false \/
  leftVote r=Some false /\ rightVote r=Some true.
Lemma vote_live r : exists x, Accepts r x.
Proof.
 destruct r as [l p]. exists (hear (match l with Some z => z | _ => false end) (match p with Some z => z | _ => false end)).
 destruct l,p; unfold Accepts,agrees; cbn; auto.
Qed.
Lemma vote_iff r :
 (forall x y, Accepts r x -> Accepts r y -> Won x=Won y) <-> SettlesVote r.
Proof.
 split.
 - destruct r as [[[|]|] [[|]|]]; unfold SettlesVote; cbn; intro H; try tauto; try (solve [auto]).
   all: first [specialize (H (hear false true) (hear true true) ltac:(unfold Accepts,agrees;cbn;auto) ltac:(unfold Accepts,agrees;cbn;auto)) |
     specialize (H (hear false true) (hear false false) ltac:(unfold Accepts,agrees;cbn;auto) ltac:(unfold Accepts,agrees;cbn;auto))]; discriminate.
 - intros [E|[E|[E F]]] [s t] [s' t']; unfold Accepts,agrees,Won; cbn;
     rewrite E; try rewrite F; intros [[?|?] [?|?]] [[?|?] [?|?]]; try congruence.
   all: destruct s,s',t,t'; cbn; congruence.
Qed.
Definition KnowBoth n a b s r :=
 Coherent n a b s /\ forall u v x y, Fits n a b s u -> Fits n a b s v ->
 Accepts r x -> Accepts r y -> ((Able n u <-> Able n v) /\ Won x=Won y).

Theorem both_iff n a b s r :
 KnowBoth n a b s r <-> Coherent n a b s /\ (a<total n (no s) \/ Covered n b s) /\ SettlesVote r.
Proof.
 split.
 - intros [[u U] H]. split; [now exists u|]. split.
   + destruct (le_lt_dec (total n (no s)) a) as [A|A]; [right|now left].
     destruct (vote_live r) as [x X]. intros i I.
     destruct (le_lt_dec (yes s i) b) as [P|P]; [|assumption].
     destruct (rival n a b s i I A P) as [v [V N]]. exfalso. apply N.
     apply (proj1 (proj1 (H _ _ _ _ (perfect n a b s A) V X X))). intros j _; reflexivity.
   + apply vote_iff. intros x y X Y. exact (proj2 (H u u x y U U X Y)).
 - intros [real [work voice]]. split; [exact real|]. intros u v x y U V X Y. split.
   + destruct work as [many|cover].
     * split; intro F; [pose proof (able_bound _ _ _ _ _ U F)|pose proof (able_bound _ _ _ _ _ V F)]; lia.
     * split; intro; eapply forced; eauto.
   + exact (proj2 (vote_iff r) voice x y X Y).
Qed.
