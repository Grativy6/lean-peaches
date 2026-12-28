(* Each question reads one freely chosen bit. The next bit is allowed
   to depend on the answers so far. *)
From Stdlib Require Import Arith List Bool ZArith Lia.
Require AtCenter DepthWords.
Import ListNotations.
Open Scope nat_scope.
Definition bit i (x:nat) := Z.testbit (Z.of_nat x) (Z.of_nat i).
Definition turn (i x:nat) := Z.to_nat (Z.lxor (Z.of_nat x) (DepthWords.size i)).
Definition low (n x:nat) := (Z.of_nat x mod DepthWords.size n)%Z.
Definition force i b x := if Bool.eqb (bit i x) b then x else turn i x.
Definition point (a:Z) (n x:nat) := Z.eqb (low n x) (a mod DepthWords.size n).

Lemma turned i x : Z.of_nat (turn i x) = Z.lxor (Z.of_nat x) (DepthWords.size i).
Proof.
  unfold turn. rewrite Z2Nat.id;[reflexivity|]. apply Z.lxor_nonneg.
  unfold DepthWords.size. split;intros;[apply Z.pow_nonneg|];lia.
Qed.

Lemma sameBit i x : bit i (turn i x)=negb (bit i x).
Proof.
  unfold bit,DepthWords.size. rewrite turned. unfold DepthWords.size.
  rewrite Z.lxor_spec,Z.pow2_bits_eqb,Z.eqb_refl by lia.
  destruct (Z.testbit _ _);reflexivity.
Qed.

Lemma outside i j x (h:i<>j) : bit j (turn i x)=bit j x.
Proof.
  unfold bit. rewrite turned. unfold DepthWords.size.
  rewrite Z.lxor_spec,Z.pow2_bits_eqb by lia.
  replace (Z.eqb (Z.of_nat i) (Z.of_nat j)) with false by (symmetry;apply Z.eqb_neq;lia).
  apply xorb_false_r.
Qed.

Lemma fixed i x : low i (turn i x) = low i x.
Proof.
  unfold low. rewrite turned. unfold DepthWords.size. apply Z.bits_inj. intro j.
  rewrite !Z.testbit_mod_pow2,Z.lxor_spec,Z.pow2_bits_eqb by lia.
  destruct (Z.ltb _ _) eqn:r;[|reflexivity]. apply Z.ltb_lt in r.
  replace (Z.eqb (Z.of_nat i) j) with false by (symmetry;apply Z.eqb_neq;lia).
  rewrite xorb_false_r. reflexivity.
Qed.

Lemma next i (x y:Z) :
  (x mod DepthWords.size (S i)=y mod DepthWords.size (S i))%Z <->
  (x mod DepthWords.size i=y mod DepthWords.size i)%Z /\
    Z.testbit x (Z.of_nat i)=Z.testbit y (Z.of_nat i).
Proof.
  split.
  - intro h. split;[exact (DepthWords.less _ _ i (S i) ltac:(lia) h)|].
    apply (f_equal (fun a => Z.testbit a (Z.of_nat i))) in h.
    unfold DepthWords.size in h. now rewrite !Z.mod_pow2_bits_low in h by lia.
  - intros [a b]. apply Z.bits_inj. intro j. unfold DepthWords.size in *.
    rewrite !Z.testbit_mod_pow2 by lia.
    destruct (Z.ltb _ _) eqn:t;[|reflexivity]. apply Z.ltb_lt in t.
    destruct (Z.eq_dec j (Z.of_nat i)) as [e|e];[now subst j;rewrite b|].
    apply (f_equal (fun v => Z.testbit v j)) in a.
    rewrite !Z.mod_pow2_bits_low in a by lia. now rewrite a.
Qed.

Inductive Reads : nat -> (nat->bool) -> Prop :=
| stop d f b (h:forall x:nat, f x=b) : Reads d f
| ask d f i u v (a:Reads d u) (b:Reads d v)
    (h:forall x, f x=if bit i x then u x else v x) : Reads (S d) f.

Lemma upper n f (h : forall x y, low n x=low n y -> f x=f y) : Reads n f.
Proof.
  revert f h. induction n as [|i ih];intros f h.
  - refine (stop 0 f (f 0) _). intro x. apply h.
    unfold low;change (DepthWords.size 0) with 1%Z. now rewrite !Z.mod_1_r.
  - assert (flat:forall b,Reads i (fun x=>f (force i b x))).
    { intro b. apply ih. intros x y s. apply h.
      assert (pin:forall z, bit i (force i b z)=b).
      { intro z. unfold force. destruct (Bool.eqb _ _) eqn:t.
        - apply Bool.eqb_true_iff. assumption.
        - rewrite sameBit. destruct (bit i z),b;cbn in t;try discriminate;reflexivity. }
      assert (old:forall z, low i (force i b z)=low i z).
      { intro z. unfold force. destruct (Bool.eqb _ _);[reflexivity|apply fixed]. }
      apply next. change (low i (force i b x)=low i (force i b y) /\ bit i (force i b x)=bit i (force i b y)).
      split;[now rewrite !old|now rewrite !pin]. }
    refine (ask _ _ i _ _ (flat true) (flat false) _). intro x.
    unfold force. now destruct (bit i x).
Qed.

Fixpoint cube (l:list nat) (f:nat->bool) (x:nat) :=
  match l with
  | [] => f x
  | i::s => xorb (cube s f x) (cube s f (turn i x))
  end.

Lemma shuffle i a b f x :
  cube (a++i::b) f x=xorb (cube (a++b) f x) (cube (a++b) f (turn i x)).
Proof.
  revert x. induction a as [|j a ih];intro x;[reflexivity|].
  assert (sw:turn i (turn j x)=turn j (turn i x)).
  { apply Nat2Z.inj. rewrite !turned, !Z.lxor_assoc.
    now rewrite (Z.lxor_comm (DepthWords.size j) (DepthWords.size i)). }
  cbn [app cube]. rewrite !ih,sw.
  enough (forall p q r s, xorb (xorb p q) (xorb r s)=xorb (xorb p r) (xorb q s)) by apply H.
  intros [] [] [] [];reflexivity.
Qed.

Lemma restrictCube i f u v (h:forall x,f x=if bit i x then u x else v x)
    l (e:~In i l) x :
    cube l f x=if bit i x then cube l u x else cube l v x.
Proof.
  revert e x. induction l as [|j l ih];intros e x;[apply h|].
  simpl in e. cbn [cube]. rewrite !ih, outside by intuition.
  destruct (bit i x);reflexivity.
Qed.

Lemma vanish d f (hf:Reads d f) l (nd:NoDup l) (big:d<length l) x : cube l f x=false.
Proof.
  revert l nd big x. induction hf as [n f b h|n f i u v a iu b iv h];intros l nd big x.
  - assert (flat:forall s y z, cube s f y=cube s f z).
    { induction s as [|j s ih];intros y z;cbn [cube];[now rewrite !h|].
      now rewrite (ih y z),(ih (turn j y) (turn j z)). }
    destruct l as [|j l];[simpl in big;lia|]. cbn [cube].
    rewrite (flat l x (turn j x));apply xorb_nilpotent.
  - assert (step:forall s,NoDup s -> n<length s -> ~In i s -> forall y,cube s f y=false).
    { intros s ns size miss y. rewrite (restrictCube _ _ _ _ h s miss),iu,iv by auto.
      now destruct (bit i y). }
    destruct (in_dec Nat.eq_dec i l) as [m|m];[|apply step;auto;lia].
    apply in_split in m as [p [q r]]. subst l. rewrite shuffle.
    pose proof (NoDup_remove_1 _ _ _ nd) as ns.
    pose proof (NoDup_remove_2 _ _ _ nd) as miss.
    assert (z:n < length (p++q)) by (rewrite length_app in big |- *;simpl in big;lia).
    now rewrite !(step _ ns z miss).
Qed.

Lemma peel l i f g (h: forall z,xorb (f z) (f (turn i z))=g z) x :
  cube (l++[i]) f x=cube l g x.
Proof.
  revert x. induction l as [|j l ih];intro x;[apply h|].
  cbn [app cube]. now rewrite !ih.
Qed.

Lemma truth p q : (p=true <-> q=true) -> p=q.
Proof. destruct p,q;intuition discriminate. Qed.

Lemma pointStep a n x :
  xorb (point a (S n) x) (point a (S n) (turn n x))=point a n x.
Proof.
  assert (p : forall z, point a (S n) z=
           andb (point a n z) (Bool.eqb (bit n z) (Z.testbit a (Z.of_nat n)))).
  { intro z. unfold point,low,bit. apply truth.
    rewrite andb_true_iff,!Z.eqb_eq,Bool.eqb_true_iff,next;reflexivity. }
  assert (r : point a n (turn n x)=point a n x) by (unfold point;now rewrite fixed).
  rewrite !p,r,sameBit.
  now destruct (point a n x),(bit n x),(Z.testbit a _).
Qed.

Lemma fullPoint a n x : cube (seq 0 n) (point a n) x=true.
Proof.
  induction n as [|n ih].
  - change (Z.eqb (Z.of_nat x mod 1) (a mod 1) = true). now rewrite !Z.mod_1_r.
  - rewrite seq_S. rewrite (peel _ n _ _ (pointStep a n));assumption.
Qed.

Definition blink (x:nat) := existsb (DepthWords.hits (Z.of_nat x)) DepthWords.book.
Definition base := 7699581298329487665230%Z.

Lemma marks x q (h:8<=q) :
  AtCenter.reports x q 2 <-> DepthWords.marked (Z.of_nat x) q=true.
Proof.
  unfold AtCenter.reports. rewrite (OriginalLoss.universal x q 2 h).
  unfold DepthWords.tag. destruct (DepthWords.marked _ _);intuition discriminate.
Qed.

Theorem actual x : blink x=true <-> exists q,8<=q /\ AtCenter.reports x q 2.
Proof.
  unfold blink. rewrite existsb_exists. split.
  - intros [r [i h]].
    assert (t:forallb (fun c=>Nat.leb 8 (DepthWords.whenAt c)) DepthWords.book=true)
      by reflexivity.
    rewrite forallb_forall in t. specialize (t r i);apply Nat.leb_le in t.
    exists (DepthWords.whenAt r);split;[assumption|].
    rewrite (marks _ _ t). unfold DepthWords.marked. apply existsb_exists.
    exists r. now rewrite Nat.eqb_refl,h.
  - intros [q [u v]]. rewrite (marks _ _ u) in v. unfold DepthWords.marked in v.
    apply existsb_exists in v as [r [i h]]. apply andb_true_iff in h. now exists r.
Qed.

Lemma rest x y q (e:low 74 x=low 74 y) (u:q<>70) (h:8<=q) :
    AtCenter.reports x q 2 <-> AtCenter.reports y q 2.
Proof.
  rewrite !(marks _ _ h). unfold DepthWords.marked. rewrite !existsb_exists.
  assert (rule:forallb (fun c=>orb (Nat.eqb (DepthWords.whenAt c) 70)
    (Nat.leb (DepthWords.width c) 74)) DepthWords.book=true) by reflexivity.
  rewrite forallb_forall in rule.
  assert (each:forall a,In a DepthWords.book -> Nat.eqb (DepthWords.whenAt a) q=true ->
      DepthWords.hits (Z.of_nat x) a=DepthWords.hits (Z.of_nat y) a).
  { intros a r d. apply Nat.eqb_eq in d. specialize (rule a r). apply orb_true_iff in rule.
    destruct rule as [s|s];[apply Nat.eqb_eq in s;lia|].
    apply Nat.leb_le in s. unfold DepthWords.hits.
    now rewrite (DepthWords.less _ _ _ _ s e). }
  split;intros [a [r t]];exists a;split;[assumption| |assumption|];
    apply andb_true_iff in t as [d v];rewrite d;cbn [andb];[now rewrite <-(each a r d)|now rewrite (each a r d)].
Qed.

Lemma special x :
    AtCenter.reports x 70 2 <-> low 74 x=base /\ low 76 x<>base.
Proof.
  rewrite (marks x 70 ltac:(lia)),<-DepthWords.same.
  change (DepthWords.late_even (Z.of_nat x)=true <-> low 74 x=base /\ low 76 x<>base).
  unfold DepthWords.late_even. now rewrite andb_true_iff,negb_true_iff,Z.eqb_eq,Z.eqb_neq.
Qed.

Lemma baseline x (h:low 74 x=base) : blink x=negb (point base 76 x).
Proof.
  apply truth. rewrite actual,negb_true_iff. unfold point. rewrite Z.eqb_neq.
  replace (base mod DepthWords.size 76)%Z with base by (vm_compute;reflexivity).
  split.
  - intros [q [b r]]. assert (s:q=70).
    { destruct (Nat.eq_dec q 70) as [v|v];[assumption|].
      set (a:=Z.to_nat 45478513161286649374798).
      assert (aa:Z.of_nat a=45478513161286649374798%Z) by (unfold a;rewrite Z2Nat.id;lia).
      assert (t:low 74 a=base) by (unfold low;rewrite aa;vm_compute;reflexivity).
      assert (pa:AtCenter.reports a 70 2).
      { apply special. split;[exact t|]. unfold low. rewrite aa. vm_compute;discriminate. }
      apply (AtCenter.single_law a q 70 b ltac:(unfold AtCenter.leN;lia));[|assumption].
      apply (rest x a q ltac:(congruence) v b);assumption. }
    subst q. now apply special in r as [_ r].
  - intros u. exists 70. split;[lia|]. apply special;auto.
Qed.

Lemma top x : xorb (blink x) (blink (turn 75 x))=point base 75 x.
Proof.
  assert (h:low 74 (turn 75 x)=low 74 x).
  { apply (DepthWords.less _ _ 74 75 ltac:(lia)),fixed. }
  destruct (Z.eq_dec (low 74 x) base) as [b|b].
  - rewrite (baseline x b),(baseline _ (eq_trans h b)),<-(pointStep base 75).
    now destruct (point base 76 x),(point base 76 (turn 75 x)).
  - assert (j:blink x=blink (turn 75 x)).
    { apply truth. rewrite !actual.
      assert (o:forall q, 8<=q -> (AtCenter.reports x q 2 <-> AtCenter.reports (turn 75 x) q 2)).
      { intros q t. destruct (Nat.eq_dec q 70) as [u|u].
        + subst. rewrite !special,h. tauto.
        + apply rest;auto. }
      split;intros [q [d a]];exists q;split;[assumption| |assumption|];apply (o q d);assumption. }
    rewrite j,xorb_nilpotent. symmetry. unfold point. apply Z.eqb_neq. intro s.
    apply b. unfold low. rewrite (DepthWords.less _ _ 74 75 ltac:(lia) s). vm_compute. reflexivity.
Qed.

Theorem odd : cube (seq 0 76) blink 0=true.
Proof.
  rewrite (seq_S 75 0). rewrite (peel _ 75 _ _ top). apply fullPoint.
Qed.

Theorem enough : Reads 76 blink.
Proof.
  apply upper. intros x y h. apply truth. rewrite !actual.
  pose proof (proj2 (AtCenter.record_law 76) (Nat.le_refl 76) x y h) as law.
  split;intros [q [d a]];exists q;split;[assumption| |assumption|];apply (law q d 2);assumption.
Qed.

Theorem needed n (h:Reads n blink) : 76<=n.
Proof.
  destruct (le_lt_dec 76 n) as [a|a];[assumption|].
  pose proof (vanish _ _ h _ (seq_NoDup 76 0) ltac:(rewrite length_seq;assumption) 0) as p.
  rewrite odd in p;discriminate.
Qed.

Theorem shorter (x:nat) :
  low 75 x=26589047229808068520014%Z <->
  low 76 x=26589047229808068520014%Z \/ low 76 x=64367979092765230229582%Z.
Proof.
  unfold low. change (DepthWords.size 76) with (DepthWords.size 75*2)%Z.
  rewrite Z.rem_mul_r by (pose proof (DepthWords.pos 75);lia).
  change (DepthWords.size 75) with 37778931862957161709568%Z.
  pose proof (Z.mod_pos_bound (Z.of_nat x) 37778931862957161709568 ltac:(lia)).
  pose proof (Z.mod_pos_bound (Z.of_nat x/37778931862957161709568) 2 ltac:(lia)).
  lia.
Qed.
