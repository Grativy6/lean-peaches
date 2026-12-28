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

Definition raw1 (i : nat) : nat := nth i [0;0;1;5;5] 0.
Definition freq1 (i : nat) : nat := nth i [1;0;0;0] 0.
Theorem file_1 : TallySheet 4 5 raw1 freq1 2 3 2 true.
Proof. exact (checkSheet 4 5 raw1 freq1 2 3 2 true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem least_1 : Lightest 4 5 raw1 0 /\ Multiplicity 5 raw1 0=1.
Proof. exact (minimum 4 5 raw1 0 1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_1 : Bounds 4 5 raw1 false 3 3 3.
Proof. exact (limits 4 5 raw1 0 1 least_1 false 3 3 3 eq_refl eq_refl eq_refl). Qed.
Theorem seven_1 : Bounds 4 5 raw1 true 1 1 3.
Proof. exact (limits 4 5 raw1 0 1 least_1 true 1 1 3 eq_refl eq_refl eq_refl). Qed.
Theorem all_1 : (Reach 4 5 raw1 lit two <-> true=true) /\ (Reach 4 5 raw1 lit Seven <-> true=true) /\ (EveryCode 4 5 raw1 lit <-> true=true).
Proof. exact (complete 4 5 raw1 freq1 2 3 2 true 3 3 1 1 file_1 two_1 seven_1 true true true eq_refl eq_refl eq_refl). Qed.
Theorem choice_1 : ChoiceClaim 4 5 raw1 false 3 0 3 3 true.
Proof. exact (checkChoice 4 5 raw1 false 3 3 3 two_1 3 0 3 3 true eq_refl eq_refl eq_refl). Qed.
Definition pin1 (i : nat) : bool := nth i [false;false;false;true;true] false.
Theorem run_1 : Run 4 5 raw1 lit (Alarm false) pin1 3 0 /\ 3<=3 /\ 0<=0 /\ (forall i u, Mix 4 5 raw1 false i u -> i<=3 -> u<=0 -> 3<=i).
Proof. exact (checkRun 4 5 raw1 false 3 0 3 3 0 pin1 choice_1 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw2 (i : nat) : nat := nth i [0;0;1;1;5] 0.
Definition freq2 (i : nat) : nat := nth i [2;0;0;0] 0.
Theorem file_2 : TallySheet 4 5 raw2 freq2 2 3 2 true.
Proof. exact (checkSheet 4 5 raw2 freq2 2 3 2 true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem least_2 : Lightest 4 5 raw2 0 /\ Multiplicity 5 raw2 0=2.
Proof. exact (minimum 4 5 raw2 0 2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_2 : Bounds 4 5 raw2 false 4 3 3.
Proof. exact (limits 4 5 raw2 0 2 least_2 false 4 3 3 eq_refl eq_refl eq_refl). Qed.
Theorem seven_2 : Bounds 4 5 raw2 true 2 1 3.
Proof. exact (limits 4 5 raw2 0 2 least_2 true 2 1 3 eq_refl eq_refl eq_refl). Qed.
Theorem all_2 : (Reach 4 5 raw2 lit two <-> false=true) /\ (Reach 4 5 raw2 lit Seven <-> false=true) /\ (EveryCode 4 5 raw2 lit <-> false=true).
Proof. exact (complete 4 5 raw2 freq2 2 3 2 true 4 3 2 1 file_2 two_2 seven_2 false false false eq_refl eq_refl eq_refl). Qed.
Theorem choice_2 : ChoiceClaim 4 5 raw2 true 1 2 2 1 false.
Proof. exact (checkChoice 4 5 raw2 true 2 1 3 seven_2 1 2 2 1 false eq_refl eq_refl eq_refl). Qed.

Definition raw3 (i : nat) : nat := nth i [0;0;1;1;5] 0.
Definition freq3 (i : nat) : nat := nth i [2;0;0;0] 0.
Theorem file_3 : TallySheet 4 5 raw3 freq3 2 3 2 true.
Proof. exact (checkSheet 4 5 raw3 freq3 2 3 2 true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem least_3 : Lightest 4 5 raw3 0 /\ Multiplicity 5 raw3 0=2.
Proof. exact (minimum 4 5 raw3 0 2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_3 : Bounds 4 5 raw3 false 4 3 3.
Proof. exact (limits 4 5 raw3 0 2 least_3 false 4 3 3 eq_refl eq_refl eq_refl). Qed.
Theorem seven_3 : Bounds 4 5 raw3 true 2 1 3.
Proof. exact (limits 4 5 raw3 0 2 least_3 true 2 1 3 eq_refl eq_refl eq_refl). Qed.
Theorem all_3 : (Reach 4 5 raw3 lit two <-> false=true) /\ (Reach 4 5 raw3 lit Seven <-> false=true) /\ (EveryCode 4 5 raw3 lit <-> false=true).
Proof. exact (complete 4 5 raw3 freq3 2 3 2 true 4 3 2 1 file_3 two_3 seven_3 false false false eq_refl eq_refl eq_refl). Qed.
Theorem choice_3 : ChoiceClaim 4 5 raw3 false 4 4 4 3 false.
Proof. exact (checkChoice 4 5 raw3 false 4 3 3 two_3 4 4 4 3 false eq_refl eq_refl eq_refl). Qed.

Definition raw4 (i : nat) : nat := nth i [0;0;0;1;7;7] 0.
Definition freq4 (i : nat) : nat := nth i [1;0;0;0;0;0] 0.
Theorem file_4 : TallySheet 6 6 raw4 freq4 3 5 2 true.
Proof. exact (checkSheet 6 6 raw4 freq4 3 5 2 true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem least_4 : Lightest 6 6 raw4 0 /\ Multiplicity 6 raw4 0=1.
Proof. exact (minimum 6 6 raw4 0 1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_4 : Bounds 6 6 raw4 false 4 5 5.
Proof. exact (limits 6 6 raw4 0 1 least_4 false 4 5 5 eq_refl eq_refl eq_refl). Qed.
Theorem seven_4 : Bounds 6 6 raw4 true 1 2 5.
Proof. exact (limits 6 6 raw4 0 1 least_4 true 1 2 5 eq_refl eq_refl eq_refl). Qed.
Theorem all_4 : (Reach 6 6 raw4 lit two <-> true=true) /\ (Reach 6 6 raw4 lit Seven <-> true=true) /\ (EveryCode 6 6 raw4 lit <-> true=true).
Proof. exact (complete 6 6 raw4 freq4 3 5 2 true 4 5 1 2 file_4 two_4 seven_4 true true true eq_refl eq_refl eq_refl). Qed.
Theorem choice_4 : ChoiceClaim 6 6 raw4 true 2 4 1 2 true.
Proof. exact (checkChoice 6 6 raw4 true 1 2 5 seven_4 2 4 1 2 true eq_refl eq_refl eq_refl). Qed.
Definition pin4 (i : nat) : bool := nth i [true;true;true;false;true;true] false.
Theorem run_4 : Run 6 6 raw4 lit (Alarm true) pin4 1 4 /\ 1<=2 /\ 4<=4 /\ (forall i u, Mix 6 6 raw4 true i u -> i<=2 -> u<=4 -> 1<=i).
Proof. exact (checkRun 6 6 raw4 true 2 4 1 2 4 pin4 choice_4 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw5 (i : nat) : nat := nth i [0;0;0;1;7;7] 0.
Definition freq5 (i : nat) : nat := nth i [1;0;0;0;0;0] 0.
Theorem file_5 : TallySheet 6 6 raw5 freq5 3 5 2 true.
Proof. exact (checkSheet 6 6 raw5 freq5 3 5 2 true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem least_5 : Lightest 6 6 raw5 0 /\ Multiplicity 6 raw5 0=1.
Proof. exact (minimum 6 6 raw5 0 1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_5 : Bounds 6 6 raw5 false 4 5 5.
Proof. exact (limits 6 6 raw5 0 1 least_5 false 4 5 5 eq_refl eq_refl eq_refl). Qed.
Theorem seven_5 : Bounds 6 6 raw5 true 1 2 5.
Proof. exact (limits 6 6 raw5 0 1 least_5 true 1 2 5 eq_refl eq_refl eq_refl). Qed.
Theorem all_5 : (Reach 6 6 raw5 lit two <-> true=true) /\ (Reach 6 6 raw5 lit Seven <-> true=true) /\ (EveryCode 6 6 raw5 lit <-> true=true).
Proof. exact (complete 6 6 raw5 freq5 3 5 2 true 4 5 1 2 file_5 two_5 seven_5 true true true eq_refl eq_refl eq_refl). Qed.
Theorem choice_5 : ChoiceClaim 6 6 raw5 true 2 3 2 2 true.
Proof. exact (checkChoice 6 6 raw5 true 1 2 5 seven_5 2 3 2 2 true eq_refl eq_refl eq_refl). Qed.
Definition pin5 (i : nat) : bool := nth i [false;true;true;false;true;true] false.
Theorem run_5 : Run 6 6 raw5 lit (Alarm true) pin5 2 3 /\ 2<=2 /\ 3<=3 /\ (forall i u, Mix 6 6 raw5 true i u -> i<=2 -> u<=3 -> 2<=i).
Proof. exact (checkRun 6 6 raw5 true 2 3 2 2 3 pin5 choice_5 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw6 (i : nat) : nat := nth i [0;0;0;1;7;7] 0.
Definition freq6 (i : nat) : nat := nth i [1;0;0;0;0;0] 0.
Theorem file_6 : TallySheet 6 6 raw6 freq6 3 5 2 true.
Proof. exact (checkSheet 6 6 raw6 freq6 3 5 2 true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem least_6 : Lightest 6 6 raw6 0 /\ Multiplicity 6 raw6 0=1.
Proof. exact (minimum 6 6 raw6 0 1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_6 : Bounds 6 6 raw6 false 4 5 5.
Proof. exact (limits 6 6 raw6 0 1 least_6 false 4 5 5 eq_refl eq_refl eq_refl). Qed.
Theorem seven_6 : Bounds 6 6 raw6 true 1 2 5.
Proof. exact (limits 6 6 raw6 0 1 least_6 true 1 2 5 eq_refl eq_refl eq_refl). Qed.
Theorem all_6 : (Reach 6 6 raw6 lit two <-> true=true) /\ (Reach 6 6 raw6 lit Seven <-> true=true) /\ (EveryCode 6 6 raw6 lit <-> true=true).
Proof. exact (complete 6 6 raw6 freq6 3 5 2 true 4 5 1 2 file_6 two_6 seven_6 true true true eq_refl eq_refl eq_refl). Qed.
Theorem choice_6 : ChoiceClaim 6 6 raw6 false 3 7 4 3 false.
Proof. exact (checkChoice 6 6 raw6 false 4 5 5 two_6 3 7 4 3 false eq_refl eq_refl eq_refl). Qed.

Definition raw7 (i : nat) : nat := nth i [0;0;1;1;6;6] 0.
Definition freq7 (i : nat) : nat := nth i [2;0;0;0;0] 0.
Theorem file_7 : TallySheet 5 6 raw7 freq7 2 4 3 true.
Proof. exact (checkSheet 5 6 raw7 freq7 2 4 3 true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem least_7 : Lightest 5 6 raw7 0 /\ Multiplicity 6 raw7 0=2.
Proof. exact (minimum 5 6 raw7 0 2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_7 : Bounds 5 6 raw7 false 4 4 4.
Proof. exact (limits 5 6 raw7 0 2 least_7 false 4 4 4 eq_refl eq_refl eq_refl). Qed.
Theorem seven_7 : Bounds 5 6 raw7 true 2 1 4.
Proof. exact (limits 5 6 raw7 0 2 least_7 true 2 1 4 eq_refl eq_refl eq_refl). Qed.
Theorem all_7 : (Reach 5 6 raw7 lit two <-> true=true) /\ (Reach 5 6 raw7 lit Seven <-> false=true) /\ (EveryCode 5 6 raw7 lit <-> false=true).
Proof. exact (complete 5 6 raw7 freq7 2 4 3 true 4 4 2 1 file_7 two_7 seven_7 true false false eq_refl eq_refl eq_refl). Qed.
Theorem choice_7 : ChoiceClaim 5 6 raw7 false 4 0 4 4 true.
Proof. exact (checkChoice 5 6 raw7 false 4 4 4 two_7 4 0 4 4 true eq_refl eq_refl eq_refl). Qed.
Definition pin7 (i : nat) : bool := nth i [false;false;false;false;true;true] false.
Theorem run_7 : Run 5 6 raw7 lit (Alarm false) pin7 4 0 /\ 4<=4 /\ 0<=0 /\ (forall i u, Mix 5 6 raw7 false i u -> i<=4 -> u<=0 -> 4<=i).
Proof. exact (checkRun 5 6 raw7 false 4 0 4 4 0 pin7 choice_7 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw8 (i : nat) : nat := nth i [0;0;0;1;1;6] 0.
Definition freq8 (i : nat) : nat := nth i [2;0;0;0;0] 0.
Theorem file_8 : TallySheet 5 6 raw8 freq8 3 4 2 true.
Proof. exact (checkSheet 5 6 raw8 freq8 3 4 2 true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem least_8 : Lightest 5 6 raw8 0 /\ Multiplicity 6 raw8 0=2.
Proof. exact (minimum 5 6 raw8 0 2 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_8 : Bounds 5 6 raw8 false 5 4 4.
Proof. exact (limits 5 6 raw8 0 2 least_8 false 5 4 4 eq_refl eq_refl eq_refl). Qed.
Theorem seven_8 : Bounds 5 6 raw8 true 2 2 4.
Proof. exact (limits 5 6 raw8 0 2 least_8 true 2 2 4 eq_refl eq_refl eq_refl). Qed.
Theorem all_8 : (Reach 5 6 raw8 lit two <-> false=true) /\ (Reach 5 6 raw8 lit Seven <-> true=true) /\ (EveryCode 5 6 raw8 lit <-> false=true).
Proof. exact (complete 5 6 raw8 freq8 3 4 2 true 5 4 2 2 file_8 two_8 seven_8 false true false eq_refl eq_refl eq_refl). Qed.
Theorem choice_8 : ChoiceClaim 5 6 raw8 true 2 2 2 2 true.
Proof. exact (checkChoice 5 6 raw8 true 2 2 4 seven_8 2 2 2 2 true eq_refl eq_refl eq_refl). Qed.
Definition pin8 (i : nat) : bool := nth i [true;true;true;false;false;true] false.
Theorem run_8 : Run 5 6 raw8 lit (Alarm true) pin8 2 2 /\ 2<=2 /\ 2<=2 /\ (forall i u, Mix 5 6 raw8 true i u -> i<=2 -> u<=2 -> 2<=i).
Proof. exact (checkRun 5 6 raw8 true 2 2 2 2 2 pin8 choice_8 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw9 (i : nat) : nat := nth i [] 0.
Definition freq9 (i : nat) : nat := nth i [] 0.
Theorem file_9 : TallySheet 0 0 raw9 freq9 0 0 0 false.
Proof. exact (checkSheet 0 0 raw9 freq9 0 0 0 false eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_9 : Bounds 0 0 raw9 false 1 0 0.
Proof. exact (noKind 0 0 raw9 false eq_refl). Qed.
Theorem seven_9 : Bounds 0 0 raw9 true 1 0 0.
Proof. exact (noKind 0 0 raw9 true eq_refl). Qed.
Theorem all_9 : (Reach 0 0 raw9 lit two <-> false=true) /\ (Reach 0 0 raw9 lit Seven <-> false=true) /\ (EveryCode 0 0 raw9 lit <-> false=true).
Proof. exact (complete 0 0 raw9 freq9 0 0 0 false 1 0 1 0 file_9 two_9 seven_9 false false false eq_refl eq_refl eq_refl). Qed.
Theorem choice_9 : ChoiceClaim 0 0 raw9 false 0 0 1 0 false.
Proof. exact (checkChoice 0 0 raw9 false 1 0 0 two_9 0 0 1 0 false eq_refl eq_refl eq_refl). Qed.

Definition raw10 (i : nat) : nat := nth i [0;0;4;4] 0.
Definition freq10 (i : nat) : nat := nth i [0;0;0] 0.
Theorem file_10 : TallySheet 3 4 raw10 freq10 2 3 2 true.
Proof. exact (checkSheet 3 4 raw10 freq10 2 3 2 true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_10 : Bounds 3 4 raw10 false 1 0 3.
Proof. exact (noKind 3 4 raw10 false eq_refl). Qed.
Theorem seven_10 : Bounds 3 4 raw10 true 1 0 3.
Proof. exact (noKind 3 4 raw10 true eq_refl). Qed.
Theorem all_10 : (Reach 3 4 raw10 lit two <-> false=true) /\ (Reach 3 4 raw10 lit Seven <-> false=true) /\ (EveryCode 3 4 raw10 lit <-> false=true).
Proof. exact (complete 3 4 raw10 freq10 2 3 2 true 1 0 1 0 file_10 two_10 seven_10 false false false eq_refl eq_refl eq_refl). Qed.
Theorem choice_10 : ChoiceClaim 3 4 raw10 true 0 0 3 0 false.
Proof. exact (checkChoice 3 4 raw10 true 1 0 3 seven_10 0 0 3 0 false eq_refl eq_refl eq_refl). Qed.

Definition raw11 (i : nat) : nat := nth i [1;2;4] 0.
Definition freq11 (i : nat) : nat := nth i [1;1;0] 0.
Theorem file_11 : TallySheet 3 3 raw11 freq11 0 1 1 false.
Proof. exact (checkSheet 3 3 raw11 freq11 0 1 1 false eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem least_11 : Lightest 3 3 raw11 0 /\ Multiplicity 3 raw11 0=1.
Proof. exact (minimum 3 3 raw11 0 1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_11 : Bounds 3 3 raw11 false 1 1 1.
Proof. exact (limits 3 3 raw11 0 1 least_11 false 1 1 1 eq_refl eq_refl eq_refl). Qed.
Theorem seven_11 : Bounds 3 3 raw11 true 1 0 1.
Proof. exact (limits 3 3 raw11 0 1 least_11 true 1 0 1 eq_refl eq_refl eq_refl). Qed.
Theorem all_11 : (Reach 3 3 raw11 lit two <-> true=true) /\ (Reach 3 3 raw11 lit Seven <-> false=true) /\ (EveryCode 3 3 raw11 lit <-> false=true).
Proof. exact (complete 3 3 raw11 freq11 0 1 1 false 1 1 1 0 file_11 two_11 seven_11 true false false eq_refl eq_refl eq_refl). Qed.
Theorem choice_11 : ChoiceClaim 3 3 raw11 false 2 1 1 1 true.
Proof. exact (checkChoice 3 3 raw11 false 1 1 1 two_11 2 1 1 1 true eq_refl eq_refl eq_refl). Qed.
Definition pin11 (i : nat) : bool := nth i [false;true;true] false.
Theorem run_11 : Run 3 3 raw11 lit (Alarm false) pin11 1 0 /\ 1<=2 /\ 0<=1 /\ (forall i u, Mix 3 3 raw11 false i u -> i<=2 -> u<=1 -> 1<=i).
Proof. exact (checkRun 3 3 raw11 false 2 1 1 1 0 pin11 choice_11 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw12 (i : nat) : nat := nth i [0;0;2;1] 0.
Definition freq12 (i : nat) : nat := nth i [1;1;0] 0.
Theorem file_12 : TallySheet 3 4 raw12 freq12 2 1 0 false.
Proof. exact (checkSheet 3 4 raw12 freq12 2 1 0 false eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem least_12 : Lightest 3 4 raw12 0 /\ Multiplicity 4 raw12 0=1.
Proof. exact (minimum 3 4 raw12 0 1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_12 : Bounds 3 4 raw12 false 3 1 1.
Proof. exact (limits 3 4 raw12 0 1 least_12 false 3 1 1 eq_refl eq_refl eq_refl). Qed.
Theorem seven_12 : Bounds 3 4 raw12 true 1 1 1.
Proof. exact (limits 3 4 raw12 0 1 least_12 true 1 1 1 eq_refl eq_refl eq_refl). Qed.
Theorem all_12 : (Reach 3 4 raw12 lit two <-> false=true) /\ (Reach 3 4 raw12 lit Seven <-> true=true) /\ (EveryCode 3 4 raw12 lit <-> false=true).
Proof. exact (complete 3 4 raw12 freq12 2 1 0 false 3 1 1 1 file_12 two_12 seven_12 false true false eq_refl eq_refl eq_refl). Qed.
Theorem choice_12 : ChoiceClaim 3 4 raw12 true 1 0 1 1 true.
Proof. exact (checkChoice 3 4 raw12 true 1 1 1 seven_12 1 0 1 1 true eq_refl eq_refl eq_refl). Qed.
Definition pin12 (i : nat) : bool := nth i [true;true;true;false] false.
Theorem run_12 : Run 3 4 raw12 lit (Alarm true) pin12 1 0 /\ 1<=1 /\ 0<=0 /\ (forall i u, Mix 3 4 raw12 true i u -> i<=1 -> u<=0 -> 1<=i).
Proof. exact (checkRun 3 4 raw12 true 1 0 1 1 0 pin12 choice_12 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw13 (i : nat) : nat := nth i [2;3;4;5] 0.
Definition freq13 (i : nat) : nat := nth i [0;1;1;1;1;0;0] 0.
Theorem file_13 : TallySheet 7 4 raw13 freq13 0 3 0 false.
Proof. exact (checkSheet 7 4 raw13 freq13 0 3 0 false eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem least_13 : Lightest 7 4 raw13 1 /\ Multiplicity 4 raw13 1=1.
Proof. exact (minimum 7 4 raw13 1 1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_13 : Bounds 7 4 raw13 false 1 3 3.
Proof. exact (limits 7 4 raw13 1 1 least_13 false 1 3 3 eq_refl eq_refl eq_refl). Qed.
Theorem seven_13 : Bounds 7 4 raw13 true 1 0 3.
Proof. exact (limits 7 4 raw13 1 1 least_13 true 1 0 3 eq_refl eq_refl eq_refl). Qed.
Theorem all_13 : (Reach 7 4 raw13 lit two <-> true=true) /\ (Reach 7 4 raw13 lit Seven <-> false=true) /\ (EveryCode 7 4 raw13 lit <-> false=true).
Proof. exact (complete 7 4 raw13 freq13 0 3 0 false 1 3 1 0 file_13 two_13 seven_13 true false false eq_refl eq_refl eq_refl). Qed.
Theorem choice_13 : ChoiceClaim 7 4 raw13 false 2 4 1 2 true.
Proof. exact (checkChoice 7 4 raw13 false 1 3 3 two_13 2 4 1 2 true eq_refl eq_refl eq_refl). Qed.
Definition pin13 (i : nat) : bool := nth i [false;true;true;true] false.
Theorem run_13 : Run 7 4 raw13 lit (Alarm false) pin13 1 2 /\ 1<=2 /\ 2<=4 /\ (forall i u, Mix 7 4 raw13 false i u -> i<=2 -> u<=4 -> 1<=i).
Proof. exact (checkRun 7 4 raw13 false 2 4 1 2 2 pin13 choice_13 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.

Definition raw14 (i : nat) : nat := nth i [0;3;3;2;8;8] 0.
Definition freq14 (i : nat) : nat := nth i [0;1;2;0;0;0;0] 0.
Theorem file_14 : TallySheet 7 6 raw14 freq14 1 5 3 true.
Proof. exact (checkSheet 7 6 raw14 freq14 1 5 3 true eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem least_14 : Lightest 7 6 raw14 1 /\ Multiplicity 6 raw14 1=1.
Proof. exact (minimum 7 6 raw14 1 1 eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem two_14 : Bounds 7 6 raw14 false 2 5 5.
Proof. exact (limits 7 6 raw14 1 1 least_14 false 2 5 5 eq_refl eq_refl eq_refl). Qed.
Theorem seven_14 : Bounds 7 6 raw14 true 1 0 5.
Proof. exact (limits 7 6 raw14 1 1 least_14 true 1 0 5 eq_refl eq_refl eq_refl). Qed.
Theorem all_14 : (Reach 7 6 raw14 lit two <-> true=true) /\ (Reach 7 6 raw14 lit Seven <-> false=true) /\ (EveryCode 7 6 raw14 lit <-> false=true).
Proof. exact (complete 7 6 raw14 freq14 1 5 3 true 2 5 1 0 file_14 two_14 seven_14 true false false eq_refl eq_refl eq_refl). Qed.
Theorem choice_14 : ChoiceClaim 7 6 raw14 false 2 4 2 2 true.
Proof. exact (checkChoice 7 6 raw14 false 2 5 5 two_14 2 4 2 2 true eq_refl eq_refl eq_refl). Qed.
Definition pin14 (i : nat) : bool := nth i [false;true;true;false;true;true] false.
Theorem run_14 : Run 7 6 raw14 lit (Alarm false) pin14 2 3 /\ 2<=2 /\ 3<=4 /\ (forall i u, Mix 7 6 raw14 false i u -> i<=2 -> u<=4 -> 2<=i).
Proof. exact (checkRun 7 6 raw14 false 2 4 2 2 3 pin14 choice_14 eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
