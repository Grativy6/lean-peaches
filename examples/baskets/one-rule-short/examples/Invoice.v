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

Definition raw1 (i x : nat) : bool := nth x (nth i [[true;true;false;false;true];[false;false;true;true;false];[false;true;true;false;true];[false;false;false;true;true]] []) false.
Definition rule1 (i : nat) : bool := nth i [false;false;true;false;true] false.
Theorem rule_1 : ValidEdit 4 5 raw1 rule1 4 true.
Proof. exact (valid 4 5 raw1 rule1 4 true eq_refl eq_refl). Qed.
Theorem price_1 : PriceReceipt 4 5 raw1 rule1 4 true 72 24.
Proof. exact (totals 4 5 raw1 rule1 4 true rule_1 72 24 eq_refl eq_refl). Qed.
Theorem edge_1 : 0 < 5 /\ (Base rule1 4 true) 0=false /\ Flips 4 5 raw1 rule1 4 true (Enlarge (Base rule1 4 true) 0)=true.
Proof. exact (neighbor 4 5 raw1 rule1 4 true rule_1 0 eq_refl eq_refl eq_refl). Qed.
Definition word1_0 (i : nat) : nat := nth i [1;2;4;5;0;3] 0.
Definition clock1_0 (i : nat) : nat := nth i [4;0;1;5;2;3] 0.
Definition late1_0 (i : nat) : bool := nth i [false;false;true;false;false] false.
Theorem path_1_0 : RecordEdit 4 5 raw1 rule1 4 true word1_0 clock1_0 late1_0 true false.
Proof. exact (verdict 4 5 raw1 rule1 4 true rule_1 word1_0 clock1_0 late1_0 true false eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word1_1 (i : nat) : nat := nth i [2;4;5;0;1;3] 0.
Definition clock1_1 (i : nat) : nat := nth i [3;4;0;5;1;2] 0.
Definition late1_1 (i : nat) : bool := nth i [true;false;true;false;false] false.
Theorem path_1_1 : RecordEdit 4 5 raw1 rule1 4 true word1_1 clock1_1 late1_1 true false.
Proof. exact (verdict 4 5 raw1 rule1 4 true rule_1 word1_1 clock1_1 late1_1 true false eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word1_2 (i : nat) : nat := nth i [0;1;2;3;4;5] 0.
Definition clock1_2 (i : nat) : nat := nth i [0;1;2;3;4;5] 0.
Definition late1_2 (i : nat) : bool := nth i [true;true;true;true;true] false.
Theorem path_1_2 : RecordEdit 4 5 raw1 rule1 4 true word1_2 clock1_2 late1_2 false false.
Proof. exact (verdict 4 5 raw1 rule1 4 true rule_1 word1_2 clock1_2 late1_2 false false eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem base_1 : EqualOn 5 late1_0 (Base rule1 4 true).
Proof. exact (least 4 5 raw1 rule1 4 true rule_1 late1_0 eq_refl). Qed.

Definition raw2 (i x : nat) : bool := nth x (nth i [[false;true;true;true;false];[true;false;false;false;true];[false;true;true;false;true];[false;false;false;true;true]] []) false.
Definition rule2 (i : nat) : bool := nth i [false;false;true;false;true] false.
Theorem rule_2 : ValidEdit 4 5 raw2 rule2 0 false.
Proof. exact (valid 4 5 raw2 rule2 0 false eq_refl eq_refl). Qed.
Theorem price_2 : PriceReceipt 4 5 raw2 rule2 0 false 24 12.
Proof. exact (totals 4 5 raw2 rule2 0 false rule_2 24 12 eq_refl eq_refl). Qed.
Theorem edge_2 : 0 < 5 /\ (Base rule2 0 false) 0=false /\ Flips 4 5 raw2 rule2 0 false (Enlarge (Base rule2 0 false) 0)=true.
Proof. exact (neighbor 4 5 raw2 rule2 0 false rule_2 0 eq_refl eq_refl eq_refl). Qed.
Definition word2_0 (i : nat) : nat := nth i [1;2;4;0;3;5] 0.
Definition clock2_0 (i : nat) : nat := nth i [3;0;1;4;2;5] 0.
Definition late2_0 (i : nat) : bool := nth i [false;false;true;false;true] false.
Theorem path_2_0 : RecordEdit 4 5 raw2 rule2 0 false word2_0 clock2_0 late2_0 false true.
Proof. exact (verdict 4 5 raw2 rule2 0 false rule_2 word2_0 clock2_0 late2_0 false true eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word2_1 (i : nat) : nat := nth i [2;4;0;1;3;5] 0.
Definition clock2_1 (i : nat) : nat := nth i [2;3;0;4;1;5] 0.
Definition late2_1 (i : nat) : bool := nth i [true;false;true;false;true] false.
Theorem path_2_1 : RecordEdit 4 5 raw2 rule2 0 false word2_1 clock2_1 late2_1 false true.
Proof. exact (verdict 4 5 raw2 rule2 0 false rule_2 word2_1 clock2_1 late2_1 false true eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word2_2 (i : nat) : nat := nth i [1;2;3;4;5;0] 0.
Definition clock2_2 (i : nat) : nat := nth i [5;0;1;2;3;4] 0.
Definition late2_2 (i : nat) : bool := nth i [false;false;false;false;false] false.
Theorem path_2_2 : RecordEdit 4 5 raw2 rule2 0 false word2_2 clock2_2 late2_2 true true.
Proof. exact (verdict 4 5 raw2 rule2 0 false rule_2 word2_2 clock2_2 late2_2 true true eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem base_2 : EqualOn 5 late2_0 (Base rule2 0 false).
Proof. exact (least 4 5 raw2 rule2 0 false rule_2 late2_0 eq_refl). Qed.

Definition raw3 (i x : nat) : bool := nth x (nth i [[false;true;true;true;false];[true;false;false;false;true];[false;true;true;false;true];[false;false;false;true;true]] []) false.
Definition rule3 (i : nat) : bool := nth i [false;false;true;false;true] false.
Theorem rule_3 : ValidEdit 4 5 raw3 rule3 4 true.
Proof. exact (valid 4 5 raw3 rule3 4 true eq_refl eq_refl). Qed.
Theorem price_3 : PriceReceipt 4 5 raw3 rule3 4 true 84 24.
Proof. exact (totals 4 5 raw3 rule3 4 true rule_3 84 24 eq_refl eq_refl). Qed.
Theorem edge_3 : 0 < 5 /\ (Base rule3 4 true) 0=false /\ Flips 4 5 raw3 rule3 4 true (Enlarge (Base rule3 4 true) 0)=true.
Proof. exact (neighbor 4 5 raw3 rule3 4 true rule_3 0 eq_refl eq_refl eq_refl). Qed.
Definition word3_0 (i : nat) : nat := nth i [1;2;4;5;0;3] 0.
Definition clock3_0 (i : nat) : nat := nth i [4;0;1;5;2;3] 0.
Definition late3_0 (i : nat) : bool := nth i [false;false;true;false;false] false.
Theorem path_3_0 : RecordEdit 4 5 raw3 rule3 4 true word3_0 clock3_0 late3_0 true false.
Proof. exact (verdict 4 5 raw3 rule3 4 true rule_3 word3_0 clock3_0 late3_0 true false eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word3_1 (i : nat) : nat := nth i [2;4;5;0;1;3] 0.
Definition clock3_1 (i : nat) : nat := nth i [3;4;0;5;1;2] 0.
Definition late3_1 (i : nat) : bool := nth i [true;false;true;false;false] false.
Theorem path_3_1 : RecordEdit 4 5 raw3 rule3 4 true word3_1 clock3_1 late3_1 true false.
Proof. exact (verdict 4 5 raw3 rule3 4 true rule_3 word3_1 clock3_1 late3_1 true false eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word3_2 (i : nat) : nat := nth i [5;1;2;4;0;3] 0.
Definition clock3_2 (i : nat) : nat := nth i [4;1;2;5;3;0] 0.
Definition late3_2 (i : nat) : bool := nth i [false;false;true;false;false] false.
Theorem path_3_2 : RecordEdit 4 5 raw3 rule3 4 true word3_2 clock3_2 late3_2 true false.
Proof. exact (verdict 4 5 raw3 rule3 4 true rule_3 word3_2 clock3_2 late3_2 true false eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem base_3 : EqualOn 5 late3_0 (Base rule3 4 true).
Proof. exact (least 4 5 raw3 rule3 4 true rule_3 late3_0 eq_refl). Qed.

Definition raw4 (i x : nat) : bool := nth x (nth i [[true;true;false;false;true];[false;false;true;true;false];[false;true;true;false;true];[false;false;false;true;true]] []) false.
Definition rule4 (i : nat) : bool := nth i [true;false;true;true;false] false.
Theorem rule_4 : ValidEdit 4 5 raw4 rule4 0 false.
Proof. exact (valid 4 5 raw4 rule4 0 false eq_refl eq_refl). Qed.
Theorem price_4 : PriceReceipt 4 5 raw4 rule4 0 false 12 12.
Proof. exact (totals 4 5 raw4 rule4 0 false rule_4 12 12 eq_refl eq_refl). Qed.
Theorem edge_4 : NoExtra 4 5 raw4 rule4 0 false.
Proof. exact (isolated 4 5 raw4 rule4 0 false 12 12 price_4 eq_refl). Qed.
Definition word4_0 (i : nat) : nat := nth i [2;5;0;1;3;4] 0.
Definition clock4_0 (i : nat) : nat := nth i [2;3;0;4;5;1] 0.
Definition late4_0 (i : nat) : bool := nth i [true;false;true;true;false] false.
Theorem path_4_0 : RecordEdit 4 5 raw4 rule4 0 false word4_0 clock4_0 late4_0 false true.
Proof. exact (verdict 4 5 raw4 rule4 0 false rule_4 word4_0 clock4_0 late4_0 false true eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem base_4 : EqualOn 5 late4_0 (Base rule4 0 false).
Proof. exact (least 4 5 raw4 rule4 0 false rule_4 late4_0 eq_refl). Qed.

Definition raw5 (i x : nat) : bool := nth x (nth i [[true;true;false;false;true];[false;false;true;true;false];[false;true;true;false;true];[false;false;false;true;true]] []) false.
Definition rule5 (i : nat) : bool := nth i [true;false;true;true;false] false.
Theorem rule_5 : ValidEdit 4 5 raw5 rule5 0 true.
Proof. exact (valid 4 5 raw5 rule5 0 true eq_refl eq_refl). Qed.
Theorem price_5 : PriceReceipt 4 5 raw5 rule5 0 true 12 12.
Proof. exact (totals 4 5 raw5 rule5 0 true rule_5 12 12 eq_refl eq_refl). Qed.
Theorem edge_5 : NoExtra 4 5 raw5 rule5 0 true.
Proof. exact (isolated 4 5 raw5 rule5 0 true 12 12 price_5 eq_refl). Qed.
Definition word5_0 (i : nat) : nat := nth i [1;2;5;0;3;4] 0.
Definition clock5_0 (i : nat) : nat := nth i [3;0;1;4;5;2] 0.
Definition late5_0 (i : nat) : bool := nth i [false;false;true;true;false] false.
Theorem path_5_0 : RecordEdit 4 5 raw5 rule5 0 true word5_0 clock5_0 late5_0 true false.
Proof. exact (verdict 4 5 raw5 rule5 0 true rule_5 word5_0 clock5_0 late5_0 true false eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem base_5 : EqualOn 5 late5_0 (Base rule5 0 true).
Proof. exact (least 4 5 raw5 rule5 0 true rule_5 late5_0 eq_refl). Qed.

Definition raw6 (i x : nat) : bool := nth x (nth i [[true;true;false];[true;false;true];[false;true;true]] []) false.
Definition rule6 (i : nat) : bool := nth i [true;true;false] false.
Theorem rule_6 : ValidEdit 3 3 raw6 rule6 0 false.
Proof. exact (valid 3 3 raw6 rule6 0 false eq_refl eq_refl). Qed.
Theorem price_6 : PriceReceipt 3 3 raw6 rule6 0 false 2 2.
Proof. exact (totals 3 3 raw6 rule6 0 false rule_6 2 2 eq_refl eq_refl). Qed.
Theorem edge_6 : NoExtra 3 3 raw6 rule6 0 false.
Proof. exact (isolated 3 3 raw6 rule6 0 false 2 2 price_6 eq_refl). Qed.
Definition word6_0 (i : nat) : nat := nth i [3;0;1;2] 0.
Definition clock6_0 (i : nat) : nat := nth i [1;2;3;0] 0.
Definition late6_0 (i : nat) : bool := nth i [true;true;false] false.
Theorem path_6_0 : RecordEdit 3 3 raw6 rule6 0 false word6_0 clock6_0 late6_0 false true.
Proof. exact (verdict 3 3 raw6 rule6 0 false rule_6 word6_0 clock6_0 late6_0 false true eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word6_1 (i : nat) : nat := nth i [3;0;1;2] 0.
Definition clock6_1 (i : nat) : nat := nth i [1;2;3;0] 0.
Definition late6_1 (i : nat) : bool := nth i [true;true;false] false.
Theorem path_6_1 : RecordEdit 3 3 raw6 rule6 0 false word6_1 clock6_1 late6_1 false true.
Proof. exact (verdict 3 3 raw6 rule6 0 false rule_6 word6_1 clock6_1 late6_1 false true eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem base_6 : EqualOn 3 late6_0 (Base rule6 0 false).
Proof. exact (least 3 3 raw6 rule6 0 false rule_6 late6_0 eq_refl). Qed.

Definition raw7 (i x : nat) : bool := nth x (nth i [[true;true;false;false];[false;false;true;true]] []) false.
Definition rule7 (i : nat) : bool := nth i [true;false;true;false] false.
Theorem rule_7 : ValidEdit 2 4 raw7 rule7 0 false.
Proof. exact (valid 2 4 raw7 rule7 0 false eq_refl eq_refl). Qed.
Theorem price_7 : PriceReceipt 2 4 raw7 rule7 0 false 4 4.
Proof. exact (totals 2 4 raw7 rule7 0 false rule_7 4 4 eq_refl eq_refl). Qed.
Theorem edge_7 : NoExtra 2 4 raw7 rule7 0 false.
Proof. exact (isolated 2 4 raw7 rule7 0 false 4 4 price_7 eq_refl). Qed.
Definition word7_0 (i : nat) : nat := nth i [2;4;0;1;3] 0.
Definition clock7_0 (i : nat) : nat := nth i [2;3;0;4;1] 0.
Definition late7_0 (i : nat) : bool := nth i [true;false;true;false] false.
Theorem path_7_0 : RecordEdit 2 4 raw7 rule7 0 false word7_0 clock7_0 late7_0 false true.
Proof. exact (verdict 2 4 raw7 rule7 0 false rule_7 word7_0 clock7_0 late7_0 false true eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem base_7 : EqualOn 4 late7_0 (Base rule7 0 false).
Proof. exact (least 2 4 raw7 rule7 0 false rule_7 late7_0 eq_refl). Qed.

Definition raw8 (i x : nat) : bool := nth x (nth i [[true;true;false;false];[false;false;true;true]] []) false.
Definition rule8 (i : nat) : bool := nth i [true;false;true;false] false.
Theorem rule_8 : ValidEdit 2 4 raw8 rule8 2 true.
Proof. exact (valid 2 4 raw8 rule8 2 true eq_refl eq_refl). Qed.
Theorem price_8 : PriceReceipt 2 4 raw8 rule8 2 true 10 6.
Proof. exact (totals 2 4 raw8 rule8 2 true rule_8 10 6 eq_refl eq_refl). Qed.
Theorem edge_8 : 1 < 4 /\ (Base rule8 2 true) 1=false /\ Flips 2 4 raw8 rule8 2 true (Enlarge (Base rule8 2 true) 1)=true.
Proof. exact (neighbor 2 4 raw8 rule8 2 true rule_8 1 eq_refl eq_refl eq_refl). Qed.
Definition word8_0 (i : nat) : nat := nth i [2;3;4;0;1] 0.
Definition clock8_0 (i : nat) : nat := nth i [3;4;0;1;2] 0.
Definition late8_0 (i : nat) : bool := nth i [true;false;false;false] false.
Theorem path_8_0 : RecordEdit 2 4 raw8 rule8 2 true word8_0 clock8_0 late8_0 true false.
Proof. exact (verdict 2 4 raw8 rule8 2 true rule_8 word8_0 clock8_0 late8_0 true false eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word8_1 (i : nat) : nat := nth i [3;4;0;1;2] 0.
Definition clock8_1 (i : nat) : nat := nth i [2;3;4;0;1] 0.
Definition late8_1 (i : nat) : bool := nth i [true;true;false;false] false.
Theorem path_8_1 : RecordEdit 2 4 raw8 rule8 2 true word8_1 clock8_1 late8_1 true false.
Proof. exact (verdict 2 4 raw8 rule8 2 true rule_8 word8_1 clock8_1 late8_1 true false eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem base_8 : EqualOn 4 late8_0 (Base rule8 2 true).
Proof. exact (least 2 4 raw8 rule8 2 true rule_8 late8_0 eq_refl). Qed.

Definition raw9 (i x : nat) : bool := nth x (nth i [[true]] []) false.
Definition rule9 (i : nat) : bool := nth i [true] false.
Theorem rule_9 : ValidEdit 1 1 raw9 rule9 0 true.
Proof. exact (valid 1 1 raw9 rule9 0 true eq_refl eq_refl). Qed.
Theorem price_9 : PriceReceipt 1 1 raw9 rule9 0 true 1 1.
Proof. exact (totals 1 1 raw9 rule9 0 true rule_9 1 1 eq_refl eq_refl). Qed.
Theorem edge_9 : NoExtra 1 1 raw9 rule9 0 true.
Proof. exact (isolated 1 1 raw9 rule9 0 true 1 1 price_9 eq_refl). Qed.
Definition word9_0 (i : nat) : nat := nth i [1;0] 0.
Definition clock9_0 (i : nat) : nat := nth i [1;0] 0.
Definition late9_0 (i : nat) : bool := nth i [false] false.
Theorem path_9_0 : RecordEdit 1 1 raw9 rule9 0 true word9_0 clock9_0 late9_0 true false.
Proof. exact (verdict 1 1 raw9 rule9 0 true rule_9 word9_0 clock9_0 late9_0 true false eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word9_1 (i : nat) : nat := nth i [1;0] 0.
Definition clock9_1 (i : nat) : nat := nth i [1;0] 0.
Definition late9_1 (i : nat) : bool := nth i [false] false.
Theorem path_9_1 : RecordEdit 1 1 raw9 rule9 0 true word9_1 clock9_1 late9_1 true false.
Proof. exact (verdict 1 1 raw9 rule9 0 true rule_9 word9_1 clock9_1 late9_1 true false eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem base_9 : EqualOn 1 late9_0 (Base rule9 0 true).
Proof. exact (least 1 1 raw9 rule9 0 true rule_9 late9_0 eq_refl). Qed.

Definition raw10 (i x : nat) : bool := nth x (nth i [] []) false.
Definition rule10 (i : nat) : bool := nth i [] false.
Theorem rule_10 : ValidEdit 0 0 raw10 rule10 0 false.
Proof. exact (valid 0 0 raw10 rule10 0 false eq_refl eq_refl). Qed.
Theorem price_10 : PriceReceipt 0 0 raw10 rule10 0 false 1 1.
Proof. exact (totals 0 0 raw10 rule10 0 false rule_10 1 1 eq_refl eq_refl). Qed.
Theorem edge_10 : NoExtra 0 0 raw10 rule10 0 false.
Proof. exact (isolated 0 0 raw10 rule10 0 false 1 1 price_10 eq_refl). Qed.
Definition word10_0 (i : nat) : nat := nth i [0] 0.
Definition clock10_0 (i : nat) : nat := nth i [0] 0.
Definition late10_0 (i : nat) : bool := nth i [] false.
Theorem path_10_0 : RecordEdit 0 0 raw10 rule10 0 false word10_0 clock10_0 late10_0 false true.
Proof. exact (verdict 0 0 raw10 rule10 0 false rule_10 word10_0 clock10_0 late10_0 false true eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word10_1 (i : nat) : nat := nth i [0] 0.
Definition clock10_1 (i : nat) : nat := nth i [0] 0.
Definition late10_1 (i : nat) : bool := nth i [] false.
Theorem path_10_1 : RecordEdit 0 0 raw10 rule10 0 false word10_1 clock10_1 late10_1 false true.
Proof. exact (verdict 0 0 raw10 rule10 0 false rule_10 word10_1 clock10_1 late10_1 false true eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem base_10 : EqualOn 0 late10_0 (Base rule10 0 false).
Proof. exact (least 0 0 raw10 rule10 0 false rule_10 late10_0 eq_refl). Qed.

Definition raw11 (i x : nat) : bool := nth x (nth i [[true;false;false;false;false];[false;true;false;false;false];[false;false;true;false;false];[true;true;false;false;false];[false;true;true;false;false];[true;true;true;false;false]] []) false.
Definition rule11 (i : nat) : bool := nth i [true;true;true;false;false] false.
Theorem rule_11 : ValidEdit 6 5 raw11 rule11 1 true.
Proof. exact (valid 6 5 raw11 rule11 1 true eq_refl eq_refl). Qed.
Theorem price_11 : PriceReceipt 6 5 raw11 rule11 1 true 60 12.
Proof. exact (totals 6 5 raw11 rule11 1 true rule_11 60 12 eq_refl eq_refl). Qed.
Theorem edge_11 : 3 < 5 /\ (Base rule11 1 true) 3=false /\ Flips 6 5 raw11 rule11 1 true (Enlarge (Base rule11 1 true) 3)=true.
Proof. exact (neighbor 6 5 raw11 rule11 1 true rule_11 3 eq_refl eq_refl eq_refl). Qed.
Definition word11_0 (i : nat) : nat := nth i [2;4;5;0;1;3] 0.
Definition clock11_0 (i : nat) : nat := nth i [3;4;0;5;1;2] 0.
Definition late11_0 (i : nat) : bool := nth i [true;false;true;false;false] false.
Theorem path_11_0 : RecordEdit 6 5 raw11 rule11 1 true word11_0 clock11_0 late11_0 true false.
Proof. exact (verdict 6 5 raw11 rule11 1 true rule_11 word11_0 clock11_0 late11_0 true false eq_refl eq_refl eq_refl eq_refl). Qed.
Definition word11_1 (i : nat) : nat := nth i [2;5;0;1;3;4] 0.
Definition clock11_1 (i : nat) : nat := nth i [2;3;0;4;5;1] 0.
Definition late11_1 (i : nat) : bool := nth i [true;false;true;true;false] false.
Theorem path_11_1 : RecordEdit 6 5 raw11 rule11 1 true word11_1 clock11_1 late11_1 true false.
Proof. exact (verdict 6 5 raw11 rule11 1 true rule_11 word11_1 clock11_1 late11_1 true false eq_refl eq_refl eq_refl eq_refl). Qed.
Theorem base_11 : EqualOn 5 late11_0 (Base rule11 1 true).
Proof. exact (least 6 5 raw11 rule11 1 true rule_11 late11_0 eq_refl). Qed.
