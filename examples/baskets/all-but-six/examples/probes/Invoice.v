From Stdlib Require Import Arith Bool Lia List.
Import ListNotations.
Require Import RunNames LineItems EveryQuote DecisionTime SlotRepair WarningFile.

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

Fixpoint cube (n:nat) (p:Mark -> bool) : bool :=
  match n with
  | 0 => p (fun _ => false)
  | S x => cube x (fun s => p (fun i => if i=?x then false else s i) &&
      p (fun i => if i=?x then true else s i))
  end.

Lemma cube_ok n p (all:cube n p=true) s :
    exists u,(forall i,i<n -> s i=u i) /\ p u=true.
Proof.
  revert p all. induction n as [|n ih];intros p all.
  - exists (fun _ => false). split;[intros;lia|exact all].
  - cbn [cube] in all. destruct (ih _ all) as [u [e y]].
    exists (fun i => if i=?n then s n else u i). split.
    + intros i hi. destruct (Nat.eqb_spec i n) as [->|a];[reflexivity|]. apply e. lia.
    + apply Bool.andb_true_iff in y. destruct (s n);[exact (proj2 y)|exact (proj1 y)].
Qed.

Lemma eq_any n (s t:Mark) (e:forall i,i<n -> s i=t i) :
    anyIndex n s=anyIndex n t.
Proof.
  induction n as [|n ih];[reflexivity|]. cbn [anyIndex].
  rewrite e,ih;[reflexivity|intros;apply e;lia|lia].
Qed.

Lemma same_score k n w l u p a (e:forall i,i<n -> l i=u i) :
    Score k n w l p a=Score k n w u p a.
Proof.
  assert (f:Free n l=Free n u) by (unfold Free;rewrite (sizes _ _ _ e);reflexivity).
  assert (b:Blocked n w l=Blocked n w u).
  { apply eq_any. intros i h. rewrite e;auto. }
  assert (g:Gaps k n w l=Gaps k n w u).
  { apply sizes. intros x h. unfold Skip. f_equal. apply eq_any. intros i r. rewrite e;auto. }
  unfold Score. rewrite b,f,g. reflexivity.
Qed.

Definition enabled n l mode p :=
  negb mode || negb (below (Free n l) p).

Lemma enabled_iff n l mode p :
    enabled n l mode p=true <-> (mode=true -> p<=Free n l).
Proof.
  unfold enabled,below. destruct mode;cbn [negb orb].
  - rewrite Bool.negb_true_iff,Nat.ltb_ge. intuition.
  - intuition discriminate.
Qed.

Definition TestCases k n w mode (hit:Mark) (locks:Menu) (r a:View) :=
  forall z,z<16 -> hit z=true -> Run k n w mode z (locks z) (r z) (a z).

Definition goodCases k n w mode (hit:Mark) (locks:Menu) (r a:View) :=
  allTests 16 (fun z => negb (hit z) ||
    (below (r z) (n+1) && below (a z) (k+1) && enabled n (locks z) mode (r z) &&
      sameN (Score k n w (locks z) (r z) (a z)) z)).

Theorem attest k n w mode hit locks r a
    (ok:goodCases k n w mode hit locks r a=true) : TestCases k n w mode hit locks r a.
Proof.
  intros z l on. pose proof (proj1 (allTests_iff _ _) ok z l) as h.
  cbv beta in h. rewrite on in h. cbn [negb orb] in h.
  rewrite !Bool.andb_true_iff in h. destruct h as [[[x y] v] s].
  apply Nat.ltb_lt in x,y. pose proof (proj1 (enabled_iff _ _ _ _) v) as cap. apply Nat.eqb_eq in s.
  split;[|exact s]. unfold Budgeted,both,leN. split;[lia|]. split;[lia|exact cap].
Qed.

Definition covered k n w mode (hit:Mark) :=
  cube n (fun l => allTests (n+1) (fun p =>
    negb (enabled n l mode p) || allTests (k+1) (fun a => hit (Score k n w l p a)))).

Definition SoundList k n w mode (hit:Mark) :=
  forall z,z<16 -> (Reach k n w mode z <-> hit z=true).

Theorem exactList k n w mode hit locks r a
    (tests:TestCases k n w mode hit locks r a) (yes:covered k n w mode hit=true) :
    SoundList k n w mode hit.
Proof.
  intros z bound. split.
  - intros [l [p [b [[g [t cap]] eq]]]].
    destruct (cube_ok n _ yes l) as [u [e x]].
    assert (f:Free n l=Free n u) by (unfold Free;rewrite (sizes _ _ _ e);reflexivity).
    assert (ok:enabled n u mode p=true).
    { apply enabled_iff. intro h. rewrite <-f. apply cap. exact h. }
    pose proof (proj1 (allTests_iff _ _) x p ltac:(unfold leN in g;lia)) as h.
    cbv beta in h. rewrite ok in h. cbn [negb orb] in h.
    assert (s:Score k n w u p b=z) by exact (eq_trans (eq_sym (same_score _ _ _ _ _ _ _ e)) eq).
    rewrite <-s. exact (proj1 (allTests_iff _ _) h b ltac:(unfold leN in t;lia)).
  - intro h. exists (locks z),(r z),(a z). exact (tests z bound h).
Qed.

Theorem verdict k n w mode hit (table:SoundList k n w mode hit) q
    (bits:(hit 2 && hit 7 && hit 9)=q) : EveryCode k n w mode <-> q=true.
Proof.
  assert (x:Reach k n w mode two <-> hit 2=true) by exact (table 2 ltac:(lia)).
  assert (y:Reach k n w mode Seven <-> hit 7=true) by exact (table 7 ltac:(lia)).
  assert (z:Reach k n w mode Nine <-> hit 9=true) by exact (table 9 ltac:(lia)).
  rewrite (gate_law _ _ _ _). unfold Probes,both. rewrite x,y,z,<-bits,!Bool.andb_true_iff. tauto.
Qed.

Definition raw0 (i : nat) : nat := nth i [0;0;0;1;1;6] 0.
Definition hit0 (i : nat) : bool := nth i [true;true;false;true;true;true;false;true;true;true;true;true;true;true;true;true] false.
Definition pins0 (i x : nat) : bool := nth x (nth i [[false;false;false;false;false;false];[true;false;false;false;false;false];[];[true;true;false;false;false;false];[false;false;false;false;false;false];[true;false;false;false;false;false];[];[true;true;true;false;false;true];[false;false;false;false;false;false];[true;false;false;false;false;false];[false;false;false;true;true;true];[true;true;false;false;false;false];[false;false;false;false;false;false];[true;false;false;false;false;false];[false;false;false;true;true;true];[true;true;false;false;false;false]] []) false.
Definition check0 (i : nat) : nat := nth i [3;3;0;4;0;0;0;2;3;3;3;3;0;0;0;0] 0.
Definition plus0 (i : nat) : nat := nth i [1;1;0;0;4;4;0;2;0;0;0;0;0;0;0;0] 0.
Theorem positive_0 : TestCases 5 6 raw0 true hit0 pins0 check0 plus0.
Proof. exact (attest 5 6 raw0 true hit0 pins0 check0 plus0 eq_refl). Qed.
Theorem closure_0 : SoundList 5 6 raw0 true hit0.
Proof. exact (exactList 5 6 raw0 true hit0 pins0 check0 plus0 positive_0 eq_refl). Qed.
Theorem full_0 : EveryCode 5 6 raw0 true <-> false=true.
Proof. exact (verdict 5 6 raw0 true hit0 closure_0 false eq_refl). Qed.

Definition raw1 (i : nat) : nat := nth i [6;1;1;0;0;6] 0.
Definition hit1 (i : nat) : bool := nth i [true;true;true;true;true;true;false;false;true;true;true;true;true;true;true;true] false.
Definition pins1 (i x : nat) : bool := nth x (nth i [[false;false;false;false;false;false];[false;false;false;true;false;false];[true;false;false;false;false;true];[false;false;false;true;true;false];[false;false;false;false;false;false];[false;false;false;true;false;false];[];[];[false;false;false;false;false;false];[false;false;false;true;false;false];[true;false;false;false;false;true];[false;false;false;true;true;false];[false;false;false;false;false;false];[false;false;false;true;false;false];[true;false;false;false;false;true];[false;false;false;true;true;false]] []) false.
Definition check1 (i : nat) : nat := nth i [2;2;4;4;0;0;0;0;2;2;2;2;0;0;0;0] 0.
Definition plus1 (i : nat) : nat := nth i [2;2;0;0;4;4;0;0;0;0;0;0;0;0;0;0] 0.
Theorem positive_1 : TestCases 5 6 raw1 true hit1 pins1 check1 plus1.
Proof. exact (attest 5 6 raw1 true hit1 pins1 check1 plus1 eq_refl). Qed.
Theorem closure_1 : SoundList 5 6 raw1 true hit1.
Proof. exact (exactList 5 6 raw1 true hit1 pins1 check1 plus1 positive_1 eq_refl). Qed.
Theorem full_1 : EveryCode 5 6 raw1 true <-> false=true.
Proof. exact (verdict 5 6 raw1 true hit1 closure_1 false eq_refl). Qed.

Definition raw2 (i : nat) : nat := nth i [0;0;1;5] 0.
Definition hit2 (i : nat) : bool := nth i [true;true;true;true;true;true;false;true;true;false;true;true;true;true;true;true] false.
Definition pins2 (i x : nat) : bool := nth x (nth i [[false;false;false;false];[true;false;false;false];[false;false;false;true];[true;false;false;false];[false;false;false;false];[true;false;false;false];[];[true;true;false;true];[false;false;false;false];[];[false;false;false;true];[true;false;false;false];[false;false;false;false];[true;false;false;false];[false;false;false;true];[true;false;false;false]] []) false.
Definition check2 (i : nat) : nat := nth i [2;2;3;3;0;0;0;1;2;0;2;2;0;0;0;0] 0.
Definition plus2 (i : nat) : nat := nth i [1;1;0;0;3;3;0;2;0;0;0;0;0;1;0;0] 0.
Theorem positive_2 : TestCases 4 4 raw2 true hit2 pins2 check2 plus2.
Proof. exact (attest 4 4 raw2 true hit2 pins2 check2 plus2 eq_refl). Qed.
Theorem closure_2 : SoundList 4 4 raw2 true hit2.
Proof. exact (exactList 4 4 raw2 true hit2 pins2 check2 plus2 positive_2 eq_refl). Qed.
Theorem full_2 : EveryCode 4 4 raw2 true <-> false=true.
Proof. exact (verdict 4 4 raw2 true hit2 closure_2 false eq_refl). Qed.

Definition raw3 (i : nat) : nat := nth i [0;3;3] 0.
Definition hit3 (i : nat) : bool := nth i [true;true;true;true;true;true;false;false;true;true;true;true;true;true;true;true] false.
Definition pins3 (i x : nat) : bool := nth x (nth i [[false;false;false];[true;false;false];[false;true;true];[true;true;false];[false;false;false];[true;false;false];[];[];[false;false;false];[true;false;false];[false;true;true];[true;true;false];[false;false;false];[true;false;false];[false;true;true];[true;true;false]] []) false.
Definition check3 (i : nat) : nat := nth i [1;1;2;2;0;0;0;0;1;1;1;1;0;0;0;0] 0.
Definition plus3 (i : nat) : nat := nth i [1;1;0;0;2;2;0;0;0;0;0;0;0;0;0;0] 0.
Theorem positive_3 : TestCases 2 3 raw3 false hit3 pins3 check3 plus3.
Proof. exact (attest 2 3 raw3 false hit3 pins3 check3 plus3 eq_refl). Qed.
Theorem closure_3 : SoundList 2 3 raw3 false hit3.
Proof. exact (exactList 2 3 raw3 false hit3 pins3 check3 plus3 positive_3 eq_refl). Qed.
Theorem full_3 : EveryCode 2 3 raw3 false <-> false=true.
Proof. exact (verdict 2 3 raw3 false hit3 closure_3 false eq_refl). Qed.

Definition raw4 (i : nat) : nat := nth i [0;0;4] 0.
Definition hit4 (i : nat) : bool := nth i [true;true;true;true;true;true;false;true;true;false;true;true;true;true;true;true] false.
Definition pins4 (i x : nat) : bool := nth x (nth i [[false;false;false];[true;false;false];[false;false;true];[true;false;false];[false;false;false];[true;false;false];[];[true;true;true];[false;false;false];[];[false;false;true];[true;false;false];[false;false;false];[true;false;false];[false;false;true];[true;false;false]] []) false.
Definition check4 (i : nat) : nat := nth i [2;2;3;3;0;0;0;1;2;0;2;2;0;0;0;0] 0.
Definition plus4 (i : nat) : nat := nth i [1;1;0;0;3;3;0;2;0;0;0;0;0;1;0;0] 0.
Theorem positive_4 : TestCases 3 3 raw4 false hit4 pins4 check4 plus4.
Proof. exact (attest 3 3 raw4 false hit4 pins4 check4 plus4 eq_refl). Qed.
Theorem closure_4 : SoundList 3 3 raw4 false hit4.
Proof. exact (exactList 3 3 raw4 false hit4 pins4 check4 plus4 positive_4 eq_refl). Qed.
Theorem full_4 : EveryCode 3 3 raw4 false <-> false=true.
Proof. exact (verdict 3 3 raw4 false hit4 closure_4 false eq_refl). Qed.
