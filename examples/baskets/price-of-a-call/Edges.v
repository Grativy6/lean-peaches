From Stdlib Require Import Arith Bool List Lia.
Require Import RunNames Retired CompleteTable Keep Roof Window Faces Radius Count Seven Courier Divider Seal.
Require Import LineItems Shortest Interval Position Quotes Routing Panel Grants Calibration.
Import ListNotations.
Require Import Columns Omissions.

Definition eight := 8.
Definition outside i := i<=42 /\ (i<15 \/ 27<i).
Definition coversBand n (f:Panel) u :=
  u<n /\ forall i, 15<=i -> i<=27 -> f u i=true.

Definition CeilingLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q =>
    implies (recorded reserve reserve fortyTwo n f) (implies (Detect fortyTwo fifteen fifteen n f q)
      (leN seven n)))))
.

Definition OutsideLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun i =>
    implies (recorded reserve reserve fortyTwo n f) (implies (Detect fortyTwo fifteen fifteen n f q)
      (implies (outside i) (leN one (cost n q i))))))))
.

Definition FullLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun u =>
    implies (recorded reserve reserve fortyTwo n f) (implies (Detect fortyTwo fifteen fifteen n f q)
      (implies (coversBand n f u) (leN eight n)))))))
.

Definition SecondLaw : Prop :=
allN (fun n => allPanels (fun f => allPanels (fun q => allN (fun i =>
    implies (recorded reserve reserve fortyTwo n f) (implies (Detect fortyTwo fifteen fifteen n f q)
      (implies (leN n seven) (implies (outside i) (leN two (cost n q i)))))))))
.

Theorem ceiling_law : CeilingLaw.
Proof.
  intros n f q actual sep.
  assert (l:14<=n+n) by exact (query_law _ _ _ _ _ fixed_law fixed_law 42 n f q actual sep
      ltac:(change(0<13);lia)).
  change(7<=n). lia.
Qed.
Lemma used n (v:Seen) i (l:i<n) (h:v i=true) : 1<=paid n v.
Proof.
  revert v i l h. induction n as [|n ih];intros v i l h. lia.
  cbn [paid]. destruct i as [|i]. rewrite h. lia.
  pose proof (ih (tail v) i ltac:(lia) h). lia.
Qed.
Lemma only_once n (v:Seen) i j (l:i<n) (h:j<n)
    (x:v i=true) (y:v j=true) (cheap:paid n v<=1) : i=j.
Proof.
  revert v i j l h x y cheap. induction n as [|n ih];intros v i j l h x y cheap. lia.
  cbn [paid]in cheap. destruct i as [|i],j as [|j].
  - reflexivity.
  - pose proof (used n (tail v) j ltac:(lia) y). rewrite x in cheap. lia.
  - pose proof (used n (tail v) i ltac:(lia) x). rewrite y in cheap. lia.
  - f_equal. exact (ih (tail v) i j ltac:(lia) ltac:(lia) x y ltac:(lia)).
Qed.
Theorem outside_law : OutsideLaw.
Proof.
  intros n f q i _ sep ex.
  destruct (sep 15 i ltac:(change (15<=15 /\ 15+15<=42);lia) (proj1 ex)
    ltac:(unfold neN,outside in *;lia))as [t [l [_ [y _]]]].
  exact (used n (col q i) t l y).
Qed.

Lemma silent {n} {f:Panel} (actual:recorded reserve reserve 42 n f)
    u (l:u<n) i (ex:outside i) : f u i=false.
Proof.
  destruct (actual u l) as [xs [len ok]].
  destruct (f u i)eqn:e. 2:reflexivity.
  assert (gap : 15<=i /\ i+15<=length xs) by exact
     (space_law _ _ _ _ _ fixed_law fixed_law xs i (proj1 (ok i) e)).
  unfold outside in ex. lia.
Qed.

Theorem full_law : FullLaw.
Proof.
  intros n f q u actual sep [l all].
  pose proof (fullMask sep)as diff.
  destruct (diff 15 27 ltac:(change(15<=15 /\ 15+15<=42);lia)
     ltac:(change(27<=42);lia) ltac:(lia)) as [z [lim other]].
  assert (ne:z<>u).
  { intro e. subst z. rewrite (all 15 ltac:(lia) ltac:(lia)),(all 27 ltac:(lia) ltac:(lia))in other. congruence. }
  assert (extra : exists e, (e=14 \/ e=27) /\ f z e<>f z (e+1)).
  { pose proof (silent actual z lim 14 ltac:(unfold outside;lia)).
    pose proof (silent actual z lim 28 ltac:(unfold outside;lia)).
    destruct (f z 15) eqn:h.
    - exists 14. split. now left. change (f z 14<>f z 15). congruence.
    - exists 27. split. now right. change (f z 27<>f z 28). congruence. }
  destruct extra as [endpt [edge extra]].
  pose (point:=fun i=>if Nat.eq_dec i 14 then endpt else 14+i).
  pose (condition:=fun i t=>t<n /\ f t (point i)<>f t (point i+1) /\
    (i=14 -> t=z) /\ (i=0 \/ i=13 -> t=u)).
  assert (each:forall i,i<15 ->exists t,condition i t).
  { intros i hi. unfold condition,point.
    destruct (Nat.eq_dec i 14)as [last|last].
    - exists z. repeat split;auto;lia.
    - destruct (Nat.eq_dec i 0) as [zero|zero].
      + subst i. exists u. split. exact l. split.
        change (f u 14<>f u 15). rewrite (silent actual u l 14 ltac:(unfold outside;lia)),
           (all 15 ltac:(lia) ltac:(lia)). discriminate. split;lia.
      + destruct (Nat.eq_dec i 13) as [v|v].
        * subst i. exists u. split. exact l. split.
          change (f u 27<>f u 28). rewrite (silent actual u l 28 ltac:(unfold outside;lia)),
            (all 27 ltac:(lia) ltac:(lia)). discriminate. split;lia.
        * destruct (diff (14+i) (14+i+1)
              ltac:(change(15<=14+i /\ 14+i+15<=42);lia)
              ltac:(change (14+i+1<=42);lia) ltac:(lia))as [t [j k]].
          exists t. repeat split;auto;lia. }
  destruct (select_each 15 condition each)as [pick good].
  assert (need:15<=n+n).
  { apply (proj1 (capacity_law _ _)).
    exists (fun i=>edgeCode (pick i) (f (pick i) (point i))). split.
    - intros i hi. pose proof (proj1 (good i hi)).
      unfold ltN,edgeCode. destruct (f (pick i) (point i));lia.
    - apply (proj2 (label_law _ _)). intros i j x y same.
      destruct (edge_diff _ _ _ _ same)as [eq bit].
      destruct (good i x)as [a [m [extraI endI]]].
      destruct (good j y)as [_ [k [extraJ endJ]]].
      rewrite <-eq in bit,k,extraJ,endJ.
      assert (id:point i=point j).
      { destruct (Nat.lt_trichotomy (point i) (point j)) as [low|[e|high]].
        - exfalso. exact (turn fixed_law fixed_law actual _ a _ _ low m k bit).
        - exact e.
        - exfalso. exact (turn fixed_law fixed_law actual _ a _ _ high k m (eq_sym bit)). }
      change (i<15)in x. change (j<15)in y. unfold point in id.
      unfold eqN. destruct (Nat.eq_dec i 14),(Nat.eq_dec j 14);lia. }
  change (8<=n). lia.
Qed.

Theorem second_law : SecondLaw.
Proof.
  intros n f q i actual sep few ex. change(n<=7)in few.
  change(2<=cost n q i). destruct (le_dec (cost n q i) 1)as [cheap|cheap]. 2:lia.
  destruct (sep 15 i ltac:(change(15<=15 /\ 15+15<=42);lia) (proj1 ex)
     ltac:(unfold neN,outside in *;lia)) as [u [l [_ [qi _]]]].
  assert (tall:8<=n).
  { apply (full_law n f q u actual sep). split. exact l.
    intros j lo hi. destruct (sep j i ltac:(change(15<=j /\ j+15<=42);lia) (proj1 ex)
      ltac:(unfold neN,outside in *;lia))as [t [k [_ [ti neq]]]].
    assert (id:t=u)by exact(only_once n (col q i) t u k l ti qi cheap).
    subst t. change (f u j<>f u i) in neq.
    rewrite (silent actual u l i ex) in neq. destruct (f u j);congruence. }
  lia.
Qed.
