From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime AllPairs BeforeGroups RuleBook SameScore Overcount EditPrice.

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

Fixpoint oneTest (n:nat) (p:nat -> bool) :=
  match n with 0 => false | S x => oneTest x p || p x end.

Lemma oneTest_sound n p : oneTest n p=true -> exists i,i<n /\ p i=true.
Proof.
  induction n as [|n ih];intro yes;[discriminate|].
  cbn [oneTest] in yes. apply Bool.orb_true_iff in yes. destruct yes as [yes|yes].
  - destruct (ih yes) as [i [h e]]. exists i. split;[lia|exact e].
  - exists n. split;[lia|exact yes].
Qed.

Definition hit n m (d:Menu) (s:Mark) :=
  allTests n (fun i => oneTest m (fun j => d i j && s j)).
Definition core n m d s :=
  hit n m d s && allTests m (fun j => negb (s j) || negb (hit n m d (Erase s j))).

Lemma any_hit m p i (l:i<m) (h:p i=true) : oneTest m p=true.
Proof.
  induction m as [|m ih];[lia|]. cbn [oneTest]. apply Bool.orb_true_iff.
  destruct (Nat.eq_dec i m) as [e|ne];[right;now subst i|left;apply ih;lia].
Qed.

Lemma hit_iff n m d s : hit n m d s=true <-> Meets n m d s.
Proof.
  unfold hit. rewrite allTests_iff. split.
  - intros x i l. destruct (oneTest_sound _ _ (x i l)) as [j [h v]].
    exists j. split;[exact h|exact (proj1 (Bool.andb_true_iff _ _) v)].
  - intros x i l. destruct (x i l) as [j [h v]].
    apply (any_hit _ _ j h). apply Bool.andb_true_iff. exact v.
Qed.

Lemma core_ok n m d s (v:core n m d s=true) : Minimal n m d s.
Proof.
  unfold core in v. rewrite Bool.andb_true_iff,allTests_iff,hit_iff in v.
  destruct v as [yes all]. apply Overcount.delete_law. split;[exact yes|].
  intros j l on small. specialize (all j l). rewrite on,(proj2 (hit_iff _ _ _ _) small) in all. discriminate.
Qed.


Definition membersOK m (s:Mark) x b := negb b || (lower x m && s x).

Theorem valid n m d s x b (group:core n m d s=true) (member:membersOK m s x b=true) :
    ValidEdit n m d s x b.
Proof.
  split;[apply core_ok;exact group|].
  intro e. change (b=true) in e. subst b.
  change ((lower x m && s x)=true) in member.
  apply Bool.andb_true_iff in member. destruct member as [l h].
  split;[apply Nat.ltb_lt;exact l|exact h].
Qed.

Definition PriceReceipt n m d s x b q low :=
  Tally m (Payment n m d s x b)=q /\ Weight m (Base s x b)=low /\
  0<low /\ low<=q /\ (q=low <-> NoExtra n m d s x b).

Theorem totals n m d s x b (ok:ValidEdit n m d s x b) q low
    (yes:Cost n m d s x b=q) (floor:Weight m (Base s x b)=low) :
    PriceReceipt n m d s x b q low.
Proof.
  subst q low. split;[apply EditPrice.price_law|].
  split;[reflexivity|]. split;[apply weight_pos|].
  split;[apply EditPrice.floor_law|apply neighbors_law];exact ok.
Qed.

Definition clocks m (w r:View) :=
  allTests m (fun j => lower (r j) m && (sameN (w (r j)) j && sameN (r (w j)) j)).
Definition RecordEdit n m d s x b (w r:View) (u:Mark) old changed :=
  Order (m+1) r /\ (forall j,j<m+1 -> w (r j)=j /\ r (w j)=j) /\
  EqualOn m u (Opposite (Early r)) /\
  (Full n m d u <-> old=true) /\
  (Flips n m d s x b u=true <-> old<>changed) /\
  ((if b then Shortened n m d s x u else Omitted n m d s u) <-> changed=true).

Lemma improving (P Q:Prop) (a b:bool) :
   (P <-> a=true) -> (P -> Q) -> (a<>b <-> ~P /\ Q) -> (Q <-> b=true).
Proof.
  destruct a,b; intuition congruence.
Qed.

Lemma declining (P Q:Prop) (a b:bool) :
   (P <-> a=true) -> (Q -> P) -> (P -> ~~Q -> Q) ->
   (a<>b <-> P /\ ~Q) -> (Q <-> b=true).
Proof.
  destruct a,b; intuition congruence.
Qed.

Theorem verdict n m d s x b (v:ValidEdit n m d s x b)
    (w r:View) (u:Mark) (old changed:bool)
    (clock:clocks (m+1) w r=true)
    (marks:allTests m (fun j => Bool.eqb (u j) (Opposite (Early r) j))=true)
    (orig:negb (EditPrice.Miss n m d u)=old)
    (now:Flips n m d s x b u=xorb old changed) :
    RecordEdit n m d s x b w r u old changed.
Proof.
  assert (inv:forall j,j<m+1 -> r j<m+1 /\ w (r j)=j /\ r (w j)=j).
  { intros j h. unfold clocks in clock. pose proof (proj1 (allTests_iff _ _) clock j h) as z.
    unfold lower,sameN in z. rewrite !Bool.andb_true_iff,Nat.ltb_lt,!Nat.eqb_eq in z. exact z. }
  assert (status:Full n m d u <-> old=true).
  { rewrite (full_law _ _ _ _). change (~Meets n m d u <-> old=true).
    pose proof (miss_law n m d u) as h.
    change (EditPrice.Miss n m d u=true <-> Meets n m d u) in h.
    rewrite <-orig,<-h. destruct (EditPrice.Miss n m d u);intuition discriminate. }
  assert (changeBit:Flips n m d s x b u=true <-> old<>changed).
  { rewrite now. destruct old,changed;intuition discriminate. }
  split.
  - split;[intros j l;exact (proj1 (inv _ l))|].
    intros i j hi hj e. exact (eq_trans (eq_sym (proj1 (proj2 (inv _ hi))))
      (eq_trans (f_equal w e) (proj1 (proj2 (inv _ hj))))).
  - split;[intros j l;exact (proj2 (inv _ l))|]. split.
    + intros j l. apply Bool.eqb_true_iff. exact (proj1 (allTests_iff _ _) marks _ l).
    + split;[exact status|]. split;[exact changeBit|].
      destruct (turn_law n m d s x u) as [weak strong].
      destruct b.
      * apply (declining _ _ _ _ status strong).
        -- intros p h. split;[exact (weak p)|]. intro sub. apply h. intro sh. exact (proj2 sh sub).
        -- rewrite <-changeBit. exact (trim_law _ _ _ _ _ _).
      * apply (improving _ _ _ _ status weak). rewrite <-changeBit.
        exact (drop_law n m d s u (proj1 v)).
Qed.

Theorem least n m d s x b (ok:ValidEdit n m d s x b) (u:Mark)
    (marks:allTests m (fun j => Bool.eqb (u j) (Base s x b j))=true) :
    EqualOn m u (Base s x b).
Proof. intros j l. apply Bool.eqb_true_iff. exact (proj1 (allTests_iff _ _) marks j l). Qed.

Theorem neighbor n m d s x b (ok:ValidEdit n m d s x b) j
    (p:lower j m=true) (a:Base s x b j=false)
    (v:Flips n m d s x b (Enlarge (Base s x b) j)=true) :
    j<m /\ Base s x b j=false /\ Flips n m d s x b (Enlarge (Base s x b) j)=true.
Proof. split;[apply Nat.ltb_lt;exact p|]. split;assumption. Qed.

Theorem isolated n m d s x b q low (p:PriceReceipt n m d s x b q low)
    (e:q=low) : NoExtra n m d s x b.
Proof. destruct p as [_ [_ [_ [_ i]]]]. exact (proj1 i e). Qed.

Definition raw0 (i x : nat) : bool := nth x (nth i [[true;true;false;false;true];[false;false;true;true;false];[false;true;true;false;true];[false;false;false;true;true]] []) false.
Definition rule0 (i : nat) : bool := nth i [false;false;true;false;true] false.
Theorem rule_0 : ValidEdit 4 5 raw0 rule0 0 false.
Proof. exact (valid 4 5 raw0 rule0 0 false eq_refl eq_refl). Qed.
Theorem price_0 : PriceReceipt 4 5 raw0 rule0 0 false 60 12.
Proof. exact (totals 4 5 raw0 rule0 0 false rule_0 60 12 eq_refl eq_refl). Qed.
Theorem edge_0 : 0 < 5 /\ (Base rule0 0 false) 0=false /\ Flips 4 5 raw0 rule0 0 false (Enlarge (Base rule0 0 false) 0)=true.
Proof. exact (neighbor 4 5 raw0 rule0 0 false rule_0 0 eq_refl eq_refl eq_refl). Qed.
Definition word0_0 (i : nat) : nat := nth i [1;2;4;0;3;5] 0.
Definition clock0_0 (i : nat) : nat := nth i [3;0;1;4;2;5] 0.
Definition late0_0 (i : nat) : bool := nth i [false;false;true;false;true] false.
Theorem path_0_0 : RecordEdit 4 5 raw0 rule0 0 false word0_0 clock0_0 late0_0 false true.
Proof. exact (verdict 4 5 raw0 rule0 0 false rule_0 word0_0 clock0_0 late0_0 false true eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word0_1 (i : nat) : nat := nth i [2;4;0;1;3;5] 0.
Definition clock0_1 (i : nat) : nat := nth i [2;3;0;4;1;5] 0.
Definition late0_1 (i : nat) : bool := nth i [true;false;true;false;true] false.
Theorem path_0_1 : RecordEdit 4 5 raw0 rule0 0 false word0_1 clock0_1 late0_1 false true.
Proof. exact (verdict 4 5 raw0 rule0 0 false rule_0 word0_1 clock0_1 late0_1 false true eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word0_2 (i : nat) : nat := nth i [4;0;1;2;3;5] 0.
Definition clock0_2 (i : nat) : nat := nth i [1;2;3;4;0;5] 0.
Definition late0_2 (i : nat) : bool := nth i [true;true;true;false;true] false.
Theorem path_0_2 : RecordEdit 4 5 raw0 rule0 0 false word0_2 clock0_2 late0_2 false true.
Proof. exact (verdict 4 5 raw0 rule0 0 false rule_0 word0_2 clock0_2 late0_2 false true eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem base_0 : EqualOn 5 late0_0 (Base rule0 0 false).
Proof. exact (least 4 5 raw0 rule0 0 false rule_0 late0_0 eq_refl). Qed.
