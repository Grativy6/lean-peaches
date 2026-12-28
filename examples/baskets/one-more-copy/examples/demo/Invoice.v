From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime SlotRepair WarningFile Rarest.

Fixpoint allTests (n:nat) (p:nat -> bool) :=
  match n with 0 => true | S x => allTests x p && p x end.

Lemma allTests_iff n p : allTests n p=true <-> forall i,i<n -> p i=true.
Proof.
  induction n as [|n ih].
  - split;intros;try reflexivity;lia.
  - cbn [allTests]. rewrite Bool.andb_true_iff,ih. split.
    + intros [h l] i hi. destruct (Nat.eq_dec i n) as [->|ne];[exact l|apply h;lia].
    + intro h. split;[intros i hi|];apply h;lia.
Qed.

Definition TallySheet k n w (freq:View) b m s nine :=
  (forall i,i<k -> Multiplicity n w i=freq i) /\ Bad n w=b /\ Missing k n w=m /\
  n=(k-m)+b+s /\ (Reach k n w lit Nine <-> nine=true).

Theorem checkSheet k n w freq b m s nine
    (counts:allTests k (fun i => sameN (Multiplicity n w i) (freq i))=true)
    (bad:Bad n w=b) (missing:Missing k n w=m) (spare:n=(k-m)+b+s)
    (flag:(below 0 b && below b m && negb (below (n+m) (k+b+2)))=nine) :
    TallySheet k n w freq b m s nine.
Proof.
  split;[intros i l;apply Nat.eqb_eq;exact (proj1 (allTests_iff _ _) counts i l)|].
  split;[exact bad|]. split;[exact missing|]. split;[exact spare|].
  rewrite (Rarest.nine_law _ _ _).
  unfold both,ltN,leN,zero,addN,two.
  rewrite bad,missing,<-flag. unfold below. rewrite !Bool.andb_true_iff,Bool.negb_true_iff,
    Nat.ltb_ge,!Nat.ltb_lt. tauto.
Qed.

Theorem minimum k n w x c
    (pos:below x k=true) (copies:Multiplicity n w x=c) (seen:below 0 c=true)
    (best:allTests k (fun i => sameN (Multiplicity n w i) 0 || negb (below (Multiplicity n w i) c))=true) :
    Lightest k n w x /\ Multiplicity n w x=c.
Proof.
  apply Nat.ltb_lt in pos,seen. split;[|exact copies]. split.
  - split;[exact pos|unfold ltN,zero;lia].
  - intros i [l z]. change (0<Multiplicity n w i) in z.
    pose proof (proj1 (allTests_iff _ _) best i l) as f.
    destruct (proj1 (Bool.orb_true_iff _ _) f) as [y|y].
    + apply Nat.eqb_eq in y. lia.
    + apply Bool.negb_true_iff,Nat.ltb_ge in y. unfold leN. lia.
Qed.

Definition Bounds k n w h b t m :=
  Missing k n w=m /\ (Reach k n w lit (Alarm h) <-> b<=t) /\
  (forall i,Band k n w h i <-> b<=i /\ i<=t) /\
  (forall p a,Within k n w h p a <-> b<=Nat.min p t /\ m<=Nat.min p t+a).

Theorem limits k n w x c (r:Lightest k n w x /\ Multiplicity n w x=c)
    h b t m (lower:Charge n w h x=b) (upper:Ceiling k n w h=t) (miss:Missing k n w=m) :
    Bounds k n w h b t m.
Proof.
  assert (range:forall i,Band k n w h i <-> b<=i /\ i<=t).
  { intro i. rewrite <-lower,<-upper. exact (interval_law _ _ _ _ _ _ (proj1 r)). }
  split;[exact miss|]. split.
  - split.
    + intro e. destruct (proj1 (Rarest.reach_law _ _ _ _) e) as [y g].
      assert (proof:Band k n w h (Charge n w h y)) by (exists y;exact g).
      destruct (proj1 (range _) proof) as [l u]. lia.
    + intro e. destruct (proj2 (range b) (conj (Nat.le_refl _) e)) as [v y].
      destruct (Rarest.build_law _ _ _ _ _ _ y) as [l [g _]].
      exists l,b,(minus (Missing k n w) b). exact g.
  - split;[exact range|]. intros p a. rewrite <-lower,<-upper,<-miss.
    exact (Rarest.budget_law _ _ _ _ _ _ _ (proj1 r)).
Qed.

Theorem noKind k n w h (miss:Missing k n w=k) :
    Bounds k n w h 1 0 k.
Proof.
  pose proof (Rarest.empty_law k n w miss h) as no.
  assert (bad:~(exists i,Band k n w h i)).
  { intros [i [x r]]. destruct (Rarest.build_law _ _ _ _ _ _ r) as [l [g _]].
    apply no. exists l,i,(minus (Missing k n w) i). exact g. }
  split;[exact miss|]. split.
  - split;[intro y;exfalso;exact (no y)|intro;lia].
  - split.
    + intro i. split;[intro g;exfalso;apply bad;exists i;assumption|lia].
    + intros p a. split;[|lia]. intros [l [i [j [r _]]]]. exfalso. apply no. exists l,i,j. exact r.
Qed.

Theorem complete k n w freq bad m spare nine b t d e
    (file:TallySheet k n w freq bad m spare nine)
    (twoBounds:Bounds k n w false b t m)
    (sevenBounds:Bounds k n w true d e m)
    (isTwo isSeven full:bool)
    (low:negb (below t b)=isTwo) (high:negb (below e d)=isSeven)
    (f:(isTwo && isSeven && nine)=full) :
    (Reach k n w lit two <-> isTwo=true) /\ (Reach k n w lit Seven <-> isSeven=true) /\
    (EveryCode k n w lit <-> full=true).
Proof.
  assert (a:Reach k n w lit two <-> isTwo=true).
  { rewrite <-low,Bool.negb_true_iff. unfold below. rewrite Nat.ltb_ge. exact (proj1 (proj2 twoBounds)). }
  assert (u:Reach k n w lit Seven <-> isSeven=true).
  { rewrite <-high,Bool.negb_true_iff. unfold below. rewrite Nat.ltb_ge. exact (proj1 (proj2 sevenBounds)). }
  split;[exact a|]. split;[exact u|].
  rewrite (gate_law _ _ _ _). unfold Probes,both.
  rewrite a,u,(proj2 (proj2 (proj2 (proj2 file)))),<-f,!Bool.andb_true_iff. tauto.
Qed.

Definition ChoiceClaim k n w h p a lo hi ok :=
  (Within k n w h p a <-> ok=true) /\
  (forall i j,(Mix k n w h i j /\ i+j=Missing k n w /\ i<=p /\ j<=a) <->
    (lo<=i /\ i<=hi /\ i+j=Missing k n w)) /\
  (forall i j,Mix k n w h i j -> i+j>=Missing k n w).

Theorem checkChoice k n w h b t m (interval:Bounds k n w h b t m)
    p a lo hi ok
    (left:Nat.max b (m-a)=lo) (upper:Nat.min p t=hi) (fits:negb (below hi lo)=ok) :
    ChoiceClaim k n w h p a lo hi ok.
Proof.
  destruct interval as [miss [_ [band total]]]. split.
  - rewrite total,<-fits,Bool.negb_true_iff. unfold below. rewrite Nat.ltb_ge. lia.
  - split.
    + intros i j.
      assert (v:Mix k n w h i j /\ i+j=Missing k n w <->
                 Band k n w h i /\ i+j=Missing k n w) by apply band_law.
      rewrite band in v. split.
      * intros [hit [eq [g l]]]. destruct (proj1 v (conj hit eq)) as [[r s] _]. lia.
      * intros [r [s eq]]. split.
        -- assert (price:b<=i /\ i<=t) by lia. exact (proj1 (proj2 v (conj price eq))).
        -- lia.
    + intros i j [l r]. exact (proj1 (proj2 (source_law _ _ _ _ _ _ _ r))).
Qed.

Theorem checkRun k n w h p a lo hi j l
    (choice:ChoiceClaim k n w h p a lo hi true)
    (cap:below n lo=false) (available:below (Free n l) lo=false)
    (add:below k j=false) (score:Score k n w l lo j=Alarm h)
    (cost:lo+j=Missing k n w) :
    Run k n w lit (Alarm h) l lo j /\ lo<=p /\ j<=a /\
      (forall i u,Mix k n w h i u -> i<=p -> u<=a -> lo<=i).
Proof.
  assert (yes:Run k n w lit (Alarm h) l lo j).
  { split;[|exact score]. split;[apply Nat.ltb_ge;exact cap|].
    split;[apply Nat.ltb_ge;exact add|intro;apply Nat.ltb_ge;exact available]. }
  pose proof (proj2 (proj1 choice) eq_refl) as minv.
  destruct (proj1 (within_law _ _ _ _ _ _) minv) as [x [[y r] [g z]]].
  destruct (build_law _ _ _ _ _ _ r) as [u [b _]].
  assert (m:x<=Missing k n w) by exact (proj1 (proj2 (proj2 r))).
  change (Missing k n w<=x+a) in z.
  assert (test:lo<=x /\ x<=hi /\ x+(Missing k n w-x)=Missing k n w).
  { apply (proj1 (proj2 choice) x (Missing k n w-x)).
    split;[exists u;exact b|]. unfold leN in g. lia. }
  assert (t:Mix k n w h lo j /\ lo+j=Missing k n w /\ lo<=p /\ j<=a).
  { apply (proj1 (proj2 choice) lo j). lia. }
  destruct t as [_ [_ [left right]]]. split;[exact yes|]. split;[assumption|]. split;[assumption|].
  intros i v [mask run] small enough.
  destruct (source_law _ _ _ _ _ _ _ run) as [[a1 g1] [bound _]].
  pose proof (charge_law _ _ _ _ _ _ _ _ run g1) as route.
  destruct (build_law _ _ _ _ _ _ route) as [m1 [w1 _]].
  change (Missing k n w<=i+v) in bound.
  pose (z1:=Nat.min i (Missing k n w)).
  assert (good:Mix k n w h z1 (Missing k n w-z1)) by (exists m1;exact w1).
  assert (low:lo<=z1 /\ z1<=hi /\ z1+(Missing k n w-z1)=Missing k n w).
  { apply (proj1 (proj2 choice) z1 (Missing k n w-z1)).
    split;[exact good|unfold z1;lia]. }
  unfold z1 in low;lia.
Qed.

Definition raw0 (i : nat) : nat := nth i [0;0;1;5;5] 0.
Definition freq0 (i : nat) : nat := nth i [1;0;0;0] 0.
Theorem file_0 : TallySheet 4 5 raw0 freq0 2 3 2 true.
Proof. exact (checkSheet 4 5 raw0 freq0 2 3 2 true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem least_0 : Lightest 4 5 raw0 0 /\ Multiplicity 5 raw0 0=1.
Proof. exact (minimum 4 5 raw0 0 1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_0 : Bounds 4 5 raw0 false 3 3 3.
Proof. exact (limits 4 5 raw0 0 1 least_0 false 3 3 3 eq_refl eq_refl eq_refl). Qed.
Theorem seven_0 : Bounds 4 5 raw0 true 1 1 3.
Proof. exact (limits 4 5 raw0 0 1 least_0 true 1 1 3 eq_refl eq_refl eq_refl). Qed.
Theorem all_0 : (Reach 4 5 raw0 lit two <-> true=true) /\ (Reach 4 5 raw0 lit Seven <-> true=true) /\ (EveryCode 4 5 raw0 lit <-> true=true).
Proof. exact (complete 4 5 raw0 freq0 2 3 2 true 3 3 1 1 file_0 two_0 seven_0 true true true eq_refl eq_refl eq_refl). Qed.
Theorem choice_0 : ChoiceClaim 4 5 raw0 true 1 2 1 1 true.
Proof. exact (checkChoice 4 5 raw0 true 1 1 3 seven_0 1 2 1 1 true eq_refl eq_refl eq_refl). Qed.
Definition pin0 (i : nat) : bool := nth i [true;true;false;true;true] false.
Theorem run_0 : Run 4 5 raw0 lit (Alarm true) pin0 1 2 /\ 1<=1 /\ 2<=2 /\ (forall i u, Mix 4 5 raw0 true i u -> i<=1 -> u<=2 -> 1<=i).
Proof. exact (checkRun 4 5 raw0 true 1 2 1 1 2 pin0 choice_0 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
