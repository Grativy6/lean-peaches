(* Can the selector just listen to one early answer? Put its wire first.
   Other early answers remain available to the final interpreter. *)
From Stdlib Require Import List Arith Lia Bool PeanoNat.
Require Import VoteOverlap Paths Middle LampDesk.
Import ListNotations.

Definition routed p := forall b x y,pick p (b::x)=pick p (b::y).
Definition wire n k := exists p,valid n (S k) 2 p /\ routed p.

Lemma bridge n p x y :
  safe n p -> In x (rows n p) -> In y (rows n p) -> below x y -> x<>y ->
  ask p (pick p y) (atRow n p y)=false /\ ask p (pick p y) (atRow n p x)=true.
Proof.
  intros G A B H ne. destruct (get _ _ _ A) as [I E],(get _ _ _ B) as [J F].
  destruct (proj2 G _ _ J I ltac:(congruence) ltac:(rewrite E,F;easy)) as [N Y].
  unfold reply in N. rewrite F in N,Y;easy.
Qed.
Lemma lit xs x : indicator xs x=1 -> In x xs.
Proof. unfold indicator;destruct in_dec;easy. Qed.
Lemma line n p k a l c b :
  safe n p -> routed p -> chain k a l c ->
  run l (fun i=>indicator (rows n p) (b::c i))<=2.
Proof.
  intros G D [_ [W B]].
  apply separate with (paint:=fun i=>
    if ask p (pick p (b::c 0)) (atRow n p (b::c i)) then 1 else 0).
  - intros;apply size1.
  - intros;destruct ask;lia.
  - intros i j I J X Y. apply lit in X,Y.
    destruct (bridge n p _ _ G X Y ltac:(apply prefix;[easy|apply B;lia])) as [N T].
    + intro E. injection E as E.
      pose proof (W i ltac:(lia)) as H. rewrite E in H. specialize (W j J);lia.
    + rewrite (D b (c 0) (c j)),N,T;easy.
Qed.
Lemma fork n p k a c :
  safe n p -> routed p -> chain k a 2 c ->
  run 2 (fun i=>indicator (rows n p) (false::c i)+indicator (rows n p) (true::c i))<=3.
Proof.
  intros G D [_ [W B]]. cbn [run].
  pose proof (size1 (rows n p) (true::c 1)) as A.
  pose proof (size1 (rows n p) (true::c 0)) as L.
  pose proof (size1 (rows n p) (false::c 1)) as K.
  pose proof (size1 (rows n p) (false::c 0)) as J.
  destruct (le_dec (indicator (rows n p) (true::c 1)+indicator (rows n p) (true::c 0)+
    indicator (rows n p) (false::c 0)) 2);[lia|].
  pose proof (lit (rows n p) (true::c 1) ltac:(lia)) as x.
  pose proof (lit (rows n p) (true::c 0) ltac:(lia)) as y.
  pose proof (lit (rows n p) (false::c 0) ltac:(lia)) as z.
  pose proof (bridge _ _ _ _ G z y ltac:(apply prefix;[easy|unfold below;auto]) ltac:(discriminate)) as R.
  destruct (bridge _ _ _ _ G y x ltac:(apply prefix;[easy|apply B;lia])) as [_ T].
  - intro E. injection E as E.
    pose proof (W 0 ltac:(lia)) as H. rewrite E in H. specialize (W 1 ltac:(lia));lia.
  - rewrite (D true (c 1) (c 0)) in T. destruct R;congruence.
Qed.

Lemma packed k a l c : 0<l -> chain k a l c ->
  Nat.min 4 (l+1) <= run l (fun i=>light (S k) 1 (false::c i)+light (S k) 1 (true::c i)).
Proof.
  intros P [E [W B]]. rewrite run_plus.
  pose proof (Nat.div_mod (S k+1-1) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (S k+1-1) 2 ltac:(lia)).
  destruct l as [|l];[cbn;lia|].
  assert (F : Nat.min 2 (1+(l-1)) <= run (S l) (fun i=>light (S k) 1 (false::c i))).
  { apply segment with (b:=low (S k) 1-a);unfold low;[lia|].
    intros i I. specialize (W i ltac:(lia)). rewrite active;[easy|].
    unfold layer,low. cbn [wt]. lia. }
  assert (T : Nat.min 2 (S l) <= run (S l) (fun i=>light (S k) 1 (true::c i))).
  { apply segment with (b:=low (S k) 1-a-1);unfold low;[lia|].
    intros i I. specialize (W i ltac:(lia)). rewrite active;[easy|].
    unfold layer,low. cbn [wt]. lia. }
  lia.
Qed.

Lemma bound n k p : valid n (S k) 2 p -> routed p -> n <= seats (S k) 1.
Proof.
  intros [L [_ C]] D. apply necessary in C.
  transitivity (mass (S k) (indicator (rows n p))).
  - rewrite number, count;[easy|apply distinct;easy|].
    intros x M. destruct (get _ _ _ M) as [I <-];auto.
  - unfold seats;cbn [mass]. apply compare_cube. intros a l c H.
    destruct (Nat.eq_dec l 0) as [->|N];[easy|].
    apply Nat.le_trans with (m:=Nat.min 4 (l+1));[|exact (packed k a l c ltac:(lia) H)].
    pose proof (line n p k a l c false C D H) as A.
    pose proof (line n p k a l c true C D H) as B.
    destruct (Nat.eq_dec l 2) as [->|N2].
    + exact (fork n p k a c C D H).
    + rewrite run_plus.
      destruct (Nat.eq_dec l 1) as [->|N1];[|lia].
      cbn [run]. pose proof (size1 (rows n p) (true::c 0)).
      pose proof (size1 (rows n p) (false::c 0)). lia.
Qed.

Theorem nothing_saved n k : wire n k <-> allows n (S k) 1.
Proof.
  rewrite capacity by lia. split.
  - intros [p [A B]];exact (bound n k p A B).
  - intro H. exists (survey (S k) 1). destruct (build n (S k) 1 ltac:(lia) H) as [L [B C]].
    split;[split;[easy|split;[intro x;specialize (B x);lia|easy]]|].
    intros b x y. specialize (B (b::x)) as F. specialize (B (b::y));lia.
Qed.
