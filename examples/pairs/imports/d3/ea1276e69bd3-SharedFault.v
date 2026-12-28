From Stdlib Require Import ZArith Lia Bool List.
Require Import SevenDesk CutPairs Cases7.
Import ListNotations.
Open Scope nat_scope.

Definition tag := list bool.
Definition label := bool -> row -> tag.
Fixpoint errors (v w:tag) : nat :=
  match v,w with
  | a::xs,b::ys => (if Bool.eqb a b then 0 else 1)+errors xs ys
  | _,_ => 0
  end.

Definition fits x q bits sent b y :=
  possible x q b y /\ length bits=length sent /\ errors bits sent<=1 /\
    (0<errors bits sent -> displayed x q b y).
Definition want k b y c z :=
  geometry y z /\ (2<=k -> answer b y=answer c z) /\ (3<=k -> b=c).
Definition succeeds k n (f:label) :=
  (forall b y,length (f b y)=n) /\
  forall x q bits b y c z, realized y -> realized z ->
    fits x q bits (f b y) b y -> fits x q bits (f c z) c z -> want k b y c z.
Definition enough k n := exists f,succeeds k n f.
Definition repeatBit n : label := fun b _=>repeat b n.

Lemma split_cost bits n b c (size:length bits=n) (diff:b<>c) :
  errors bits (repeat b n)+errors bits (repeat c n)=n.
Proof.
  subst n. induction bits as [|a xs ih];[reflexivity|].
  destruct a,b,c;try congruence;cbn in *;lia.
Qed.

Theorem intact x q b y (h:possible x q b y) (e:total x=0%Z) : same y x.
Proof.
  destruct (restore _ _ _ _ h) as [i [eq _]]. intro j. rewrite eq. unfold bump. rewrite e.
  destruct (eqSite j i);lia.
Qed.

Theorem together x q bits b y c z k n (pos:1<=k) (budget:k<=n)
    (first:fits x q bits (repeat b n) b y)
    (other:fits x q bits (repeat c n) c z) : want k b y c z.
Proof.
  destruct first as [aa [l [r t]]]. destruct other as [h [_ [s u]]].
  rewrite repeat_length in l. destruct (Bool.bool_dec b c) as [eq|diff].
  - subst c. pose proof (unique _ _ _ _ _ aa h) as E.
    split;[intros i _;exact (E i)|].
    split;[intro;exact (same_read _ _ _ E)|auto].
  - pose proof (split_cost _ _ _ _ l diff).
    assert (e:total x=0%Z).
    { destruct (Nat.eq_dec (errors bits (repeat b n)) 0).
      - rewrite (same_total _ _ (proj1 (u ltac:(lia)))). exact (proj1 h).
      - rewrite (same_total _ _ (proj1 (t ltac:(lia)))). exact (proj1 aa). }
    split.
    + intros i _. rewrite (intact _ _ _ _ aa e i),(intact _ _ _ _ h e i). reflexivity.
    + split;[intro;rewrite <-(proj2 (t ltac:(lia))),<-(proj2 (u ltac:(lia)));reflexivity|lia].
Qed.

Theorem repeated k n (pos:1<=k) (budget:k<=n) : succeeds k n (repeatBit n).
Proof.
  split;[intros;apply repeat_length|].
  intros x q bits b y c z _ _ a1 a2. exact (together x q bits b y c z k n pos budget a1 a2).
Qed.

Lemma self bits : errors bits bits=0.
Proof. induction bits as [|[] xs ih];cbn;auto. Qed.
Lemma cheap v w : errors v w<=length w.
Proof.
  revert v. induction w as [|a w ih];intros [|b v];cbn;try lia.
  destruct (Bool.eqb b a);specialize (ih v);lia.
Qed.

Lemma middle (v w:tag) (le:length v=length w) (hi:length w<=2) :
  exists t,length t=length w /\ errors t v<=1 /\ errors t w<=1.
Proof.
  destruct v as [|a v],w as [|b w];cbn in *;try lia.
  - exists [];cbn;lia.
  - exists (a::w). cbn. rewrite self,Bool.eqb_reflx. pose proof (cheap w v).
    destruct (Bool.eqb a b);lia.
Qed.

Lemma sound_tag x q b y bits (ok:possible x q b y) : fits x q bits bits b y.
Proof. unfold fits. rewrite self. split;[exact ok|]. repeat split;try lia;auto. Qed.

Lemma quiet x b q bits sent (l:length bits=length sent) (t:errors bits sent<=1)
    (e:total x=0%Z) (s:q=answer b x) : fits x q bits sent b x.
Proof. split;[split;[assumption|left;intro;reflexivity]|]. split;[assumption|].
  split;[assumption|]. intros _. split;[intro;reflexivity|assumption]. Qed.

Theorem first k n f (ok:succeeds k n f) : 1<=n.
Proof.
  destruct ok as [len meet]. destruct n;[|lia].
  assert (empty:forall b y,f b y=[]) by (intros b y;apply length_zero_iff_nil,len).
  destruct vectors as [A [B _]].
  specialize (meet received 797%Z [] false (rival false) true (rival true) A B).
  rewrite !empty in meet.
  pose proof (proj1 (meet (sound_tag _ _ _ _ [] (allowed false))
    (sound_tag _ _ _ _ [] (allowed true))) ab ltac:(discriminate)) as E.
  discriminate E.
Qed.

Theorem second k n f (ok:succeeds k n f) (level:2<=k) : 2<=n.
Proof.
  destruct ok as [len meet]. destruct (le_dec 2 n);[assumption|].
  assert (ok:possible Cases7.porch 783%Z false Cases7.porch).
  { split;[apply balanced|left;intro;reflexivity]. }
  set (t:=f false Cases7.porch).
  assert (other:fits Cases7.porch 783%Z t (f true Cases7.porch) true Cases7.porch).
  { apply quiet;[unfold t;now rewrite !len|eapply Nat.le_trans;[apply cheap|rewrite len;lia]|apply balanced|reflexivity]. }
  pose proof (meet _ _ _ _ _ _ _ (proj1 vectors) (proj1 vectors) (sound_tag _ _ _ _ t ok) other).
  pose proof (proj1 (proj2 H) level) as E. discriminate E.
Qed.

Theorem third k n f (ok:succeeds k n f) (level:3<=k) : 3<=n.
Proof.
  destruct ok as [len meet]. destruct (le_dec 3 n);[assumption|].
  destruct (middle (f false equalQ) (f true equalQ) ltac:(now rewrite !len)
    ltac:(rewrite len;lia)) as [bits [l [a b]]].
  pose proof (proj2 (proj2 vectors)) as live.
  specialize (meet equalQ 765%Z bits false equalQ true equalQ live live).
  assert (left:fits equalQ 765%Z bits (f false equalQ) false equalQ).
  { apply quiet;[now rewrite l,!len|exact a|apply balanced|reflexivity]. }
  assert (right:fits equalQ 765%Z bits (f true equalQ) true equalQ).
  { apply quiet;[exact l|exact b|apply balanced|reflexivity]. }
  pose proof (proj2 (proj2 (meet left right)) level). discriminate.
Qed.

Theorem price k n (lo:1<=k) (hi:k<=3) : enough k n <-> k<=n.
Proof.
  split.
  - intros [f h]. pose proof (first _ _ _ h). pose proof (second _ _ _ h).
    pose proof (third _ _ _ h). lia.
  - intro e. exists (repeatBit n). now apply repeated.
Qed.
