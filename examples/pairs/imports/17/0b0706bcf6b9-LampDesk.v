(* Any set of sites may be occupied, including none or all. *)
From Stdlib Require Import List Arith Lia Bool PeanoNat.
Require Import VoteOverlap Paths Middle.
Import ListNotations.

Record Plan := Make {
  first : nat->mask;
  pick : mask->nat;
  ask : nat->nat->bool
}.
Definition reply p i := ask p (pick p (first p i)) i.
Definition World := nat -> Prop.
Definition one (w:World) := exists x,w x /\ forall y,w y -> y=x.
Definition agrees n p i (w:World) :=
  (forall j,w j -> j<n) /\
  (forall k,on (first p i) k <-> exists j,w j /\ on (first p j) k) /\
  (reply p i=true <-> exists j,w j /\ ask p (pick p (first p i)) j=true).
Definition earns n p i :=
  (exists w,agrees n p i w) /\ forall w,agrees n p i w -> one w.
Definition correct n p := forall i,i<n -> earns n p i.
Definition safe n p :=
  (forall i,i<n -> (exists k,on (first p i) k) \/ reply p i=true) /\
  forall i j,i<n -> j<n -> i<>j -> below (first p j) (first p i) ->
    reply p i=false /\ ask p (pick p (first p i)) j=true.
Definition valid n d q p :=
  (forall i,i<n -> length (first p i)=d) /\
  (forall x,pick p x<q) /\ correct n p.
Definition allows n d q := exists p,valid n d q p.

Lemma solo n p i : i<n -> agrees n p i (fun j=>j=i).
Proof.
  intro L. unfold agrees,reply. split;[intros;congruence || lia|].
  split;[intro k|];split;[eauto|intros [j [-> H]];exact H|eauto|intros [j [-> H]];exact H].
Qed.
Lemma supported x : (exists k,on x k) \/ (forall k,~on x k).
Proof.
  induction x as [|[|] x IH].
  - right;intros [|k];easy.
  - left;exists 0;easy.
  - destruct IH as [[i H]|M];[left;exists (S i);exact H|].
    right. intros [|i];[easy|exact (M i)].
Qed.
Lemma necessary n p : correct n p -> safe n p.
Proof.
  intro ok. split.
  - intros i L. destruct (supported (first p i)) as [Y|N];[auto|].
    destruct (Bool.bool_dec (reply p i) true) as [Y|N'];[auto|].
    exfalso. assert (A : agrees n p i (fun _=>False)).
    { split;[easy|]. split;[intro k;split;[intro E;exfalso;exact (N k E)|firstorder]|split;[tauto|firstorder]]. }
    destruct (proj2 (ok i L) _ A) as [x [H _]];contradiction.
  - intros i j I J ne B.
    assert (D : (ask p (pick p (first p i)) j=true -> reply p i=true) -> False).
    { intro H. assert (A : agrees n p i (fun x=>x=i \/ x=j)).
      { split;[intros x [-> | ->];easy|]. split.
        - intro k;split;[intro K;exists i;auto|].
          intros [x [[-> | ->] Y]];[exact Y|exact (B k Y)].
        - split;[intro K;exists i;auto|].
          intros [x [[-> | ->] Y]];auto. }
      destruct (proj2 (ok i I) _ A) as [x [_ U]].
      apply ne. transitivity x;[apply U;auto|symmetry;apply U;auto]. }
    destruct (reply p i), (ask p (pick p (first p i)) j);tauto || intuition discriminate.
Qed.

Lemma sufficient n p : safe n p -> correct n p.
Proof.
  intros [P D] i L. split;[exists (fun j=>j=i);apply solo;easy|].
  intros w [F [A H]].
  assert (U : forall j,w j -> j=i).
  { intros j W. destruct (Nat.eq_dec i j);[easy|].
    destruct (D i j L (F j W) n0) as [N Y].
    - intros k K. apply (A k). exists j;easy.
    - rewrite (proj2 H (ex_intro _ j (conj W Y))) in N;discriminate. }
  assert (E : exists j,w j).
  { destruct (P i L) as [[k K]|R].
    - destruct (proj1 (A k) K);firstorder.
    - destruct (proj1 H R);firstorder. }
  destruct E as [j W]. exists i. rewrite (U j W) in W;easy.
Qed.
Lemma injective n p (G:safe n p) i j :
  i<n -> j<n -> first p i=first p j -> i=j.
Proof.
  intros I J E. destruct (Nat.eq_dec i j) as [Y|N];[easy|].
  destruct (proj2 G i j I J N ltac:(rewrite E;unfold below;auto)) as [_ A].
  destruct (proj2 G j i J I ltac:(easy) ltac:(rewrite E;unfold below;auto)) as [B _].
  unfold reply in B. rewrite E in A;congruence.
Qed.

Definition rows n p := map (first p) (seq 0 n).
Definition atRow n p x := findMask x (rows n p).
Lemma count n p : length (rows n p)=n.
Proof. unfold rows;rewrite length_map,length_seq;easy. Qed.
Lemma distinct n p (G:safe n p) : NoDup (rows n p).
Proof.
  apply coded;[apply seq_NoDup|]. intros i j I J.
  apply in_seq in I. apply in_seq in J. apply (injective _ _ G);lia.
Qed.
Lemma get n p x : In x (rows n p) ->
   atRow n p x<n /\ first p (atRow n p x)=x.
Proof.
  intro M. destruct (codec _ _ M) as [L E]. rewrite count in L. unfold atRow.
  set (i:=findMask x (rows n p)) in *.
  split;[easy|].
  assert (R : nth i (rows n p) []=first p i).
  { unfold rows. rewrite (nth_indep _ _ (first p 0)) by (rewrite length_map,length_seq;easy).
    rewrite map_nth,seq_nth by easy. easy. }
  congruence.
Qed.
Definition paint n p q x :=
  if ask p (pick p x) (atRow n p x) then q else pick p x.
Lemma lower_color n p q x y :
  safe n p -> (forall z,pick p z<q) ->
  In x (rows n p) -> In y (rows n p) -> below x y -> x<>y ->
  paint n p q x <> paint n p q y.
Proof.
  intros G B A M U ne. destruct (get _ _ _ A) as [I E],(get _ _ _ M) as [J F].
  destruct (proj2 G _ _ J I ltac:(congruence) ltac:(rewrite E,F;easy)) as [N Y].
  unfold paint. unfold reply in N. rewrite F in N,Y. rewrite N.
  destruct (ask p (pick p x) (atRow n p x)) eqn:L.
  - specialize (B y);lia.
  - intro eq. rewrite eq in L;congruence.
Qed.
Theorem upper n d q p : valid n d q p -> n<=seats d q.
Proof.
  intros [W [B C]]. apply necessary in C. rewrite <-(count n p) at 1.
  apply color_bound with (paint:=paint n p q).
  - apply distinct;easy.
  - intros x A. destruct (get _ _ _ A) as [I <-]. apply W;easy.
  - intros x _. specialize (B x). unfold paint. destruct ask;lia.
  - intros x y;apply lower_color;easy.
Qed.

Lemma subset_hit x y : length x=length y -> below x y -> hit x y=wt x.
Proof.
  revert y. induction x as [|[|] x ih];intros [|[|] y] L H;try easy.
  - cbn. rewrite ih with (y:=y);[easy|cbn in L;lia|intros i;exact (H (S i))].
  - specialize (H 0 eq_refl);discriminate.
  - cbn. apply ih;[cbn in L;lia|intros i;exact (H (S i))].
  - cbn. apply ih;[cbn in L;lia|intros i;exact (H (S i))].
Qed.
Lemma strict x y : length x=length y -> below x y -> x<>y -> wt x<wt y.
Proof.
  intros L B N. destruct (stats x y L) as [_ [_ [G [_ E]]]].
  pose proof (subset_hit x y L B). destruct (Nat.eq_dec (wt x) (wt y));[exfalso;auto|lia].
Qed.
Lemma nonempty x : 0<wt x -> exists k,on x k.
Proof.
  induction x as [|[|] x IH]; cbn [wt];intro p;[easy|exists 0;easy|].
  destruct (IH p) as [i h]. exists (S i);easy.
Qed.
Definition atSite d q i := nth i (menu d q) [].
Definition selector d q (x:mask) := Nat.min (q-1) (wt x-low d q-1).
Definition survey d q := Make (atSite d q) (selector d q)
  (fun j i=>wt (atSite d q i)<=?low d q+j).
Lemma inside n d q (H:n<=seats d q) i :
  i<n -> length (atSite d q i)=d /\ layer d q (atSite d q i).
Proof.
  rewrite total in H. intro I. apply menu_in. apply nth_In. lia.
Qed.
Lemma apart n d q (H:n<=seats d q) i j :
  i<n -> j<n -> i<>j -> atSite d q i <> atSite d q j.
Proof.
  rewrite total in H. intros I J N E. apply N.
  apply (proj1 (NoDup_nth (menu d q) []) (clean _ _ _) i j);auto;lia.
Qed.
Theorem build n d q : 0<q -> n<=seats d q -> valid n d q (survey d q).
Proof.
  intros Q H. split;[intros i I;exact (proj1 (inside _ _ _ H i I))|].
  split;[intro x;cbn [survey pick];unfold selector;lia|].
  apply sufficient. split.
  - intros i _. unfold reply;cbn [survey first pick ask].
    destruct (Nat.eq_dec 0 (wt (atSite d q i)));[right;apply Nat.leb_le;lia|left;apply nonempty;lia].
  - intros i j I J N B. cbn [survey first] in B.
    destruct (inside _ _ _ H i I) as [L W], (inside _ _ _ H j J) as [K V].
    pose proof (strict (atSite d q j) (atSite d q i) ltac:(rewrite L,K;easy) B (apart _ _ _ H j i J I ltac:(easy))).
    unfold reply;cbn [survey ask pick first]. unfold selector. unfold layer in *.
    rewrite Nat.leb_gt,Nat.leb_le. lia.
Qed.
Theorem capacity n d q : 0<q -> (allows n d q <-> n<=seats d q).
Proof. intro H. split;[intros [p P];apply (upper n d q p P)|intro L;exists (survey d q);apply build;easy]. Qed.
