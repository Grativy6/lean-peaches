From Stdlib Require Import ZArith Lia List.
Require Import Distance27 Fixed27 Delivered.
Import ListNotations.
Open Scope Z_scope.

Fixpoint subsets (p:list Z) : list (list Z) :=
  match p with
  | [] => [[]]
  | x::s => let tail:=subsets s in tail ++ map (cons x) tail
  end.
Lemma includes p d : In (keep p d) (subsets p).
Proof.
  unfold keep. induction p as [|m p h];[left;reflexivity|].
  cbn [subsets filter]. apply in_app_iff. destruct (negb (existsb (Z.eqb m) d)).
  - right;now apply in_map.
  - now left.
Qed.
Definition sound p := forallb (fun u => ((length u <? 6)%nat || (444014 <=? stride u))%bool) (subsets p).
Lemma strong p q : sound q=true -> legal q -> NoDup q -> length q=9%nat -> incl q p -> decodes p.
Proof.
  intros s ok nd len has. apply (proj2 (recover p)).
  intros b u v x y hx hy h. set (a:=keep q [b;u;v]).
  pose proof (keep_length q [b;u;v] nd) as l. rewrite len in l. cbn [length] in l.
  pose proof (proj1 (forallb_forall _ _) s a (includes q [b;u;v])) as cert.
  apply Bool.orb_true_iff in cert. destruct cert as [low|bill].
  - apply Nat.ltb_lt in low. unfold a in low. lia.
  - apply Z.leb_le in bill. assert (good:valid a).
    { intros m H. apply legal_pool,ok. apply kept in H. exact (proj1 H). }
    apply (proj2 (uniform_price _ good) bill x y hx hy).
    intros m e. apply h. exact (keep_subset _ _ _ has _ e).
Qed.
Lemma left_sound : sound leftPanel=true.
Proof. vm_compute;reflexivity. Qed.
Lemma right_sound : sound rightPanel=true.
Proof. vm_compute;reflexivity. Qed.
Lemma cover_ok p : covers p -> decodes p.
Proof.
  intros [h|h].
  - refine (strong _ _ left_sound _ _ eq_refl h).
    + intros m a. cbn [leftPanel In] in a. cbn [pool In]. tauto.
    + unfold leftPanel. repeat constructor;cbn;lia.
  - refine (strong _ _ right_sound _ _ eq_refl h).
    + intros m a. cbn [rightPanel In] in a. cbn [pool In]. tauto.
    + unfold rightPanel. repeat constructor;cbn;lia.
Qed.

Lemma demand p : legal p -> identifies p -> forall b u v g,
    stride (keep pool ([b;u;v]++g))<397594 -> exists m, In m g /\ In m p.
Proof.
  intros good ok b u v g bad.
  destruct (existsb (fun m=>existsb (Z.eqb m) p) g) eqn:e.
  - apply existsb_exists in e. destruct e as [m [a k]].
    apply existsb_exists in k. destruct k as [x [s t]]. apply Z.eqb_eq in t. subst m.
    exists x. exact (conj a s).
  - set (a:=keep pool ([b;u;v]++g)).
    assert (sub:incl (keep p [b;u;v]) a).
    { intros i m. apply kept in m. apply kept. destruct m as [yes no].
      split;[now apply good|]. rewrite in_app_iff. intros [x|x];[contradiction|].
      apply Bool.not_true_iff_false in e. apply e. apply existsb_exists.
      exists i. split;[exact x|]. apply existsb_exists. exists i. exact (conj yes (Z.eqb_refl i)). }
    assert (V:valid a) by (intros m Y;apply legal_pool;apply kept in Y;exact (proj1 Y)).
    assert (okA: only a).
    { intros x hx H. refine (proj1 (recover_actual p) ok b u v x hx _).
      exact (fun m M => H m (sub m M)). }
    exfalso. exact (Z.lt_irrefl _ (Z.le_lt_trans _ _ _ (proj1 (actual_price a V) okA) bad)).
Qed.

Theorem necessary p : legal p -> identifies p -> covers p.
Proof.
  intros ok h.
  assert (h22: In 22 p \/ In 33 p).
  { destruct (demand p ok h 23 29 31 [22;33] ltac:(vm_compute;reflexivity)) as [i [m b]].
    destruct m as [<- | [<- | []]];[left|right];exact b. }
  assert (h23: In 23 p).
  { destruct (demand p ok h 29 31 25 [23] ltac:(vm_compute;reflexivity)) as [i [m b]].
    destruct m as [<- | []]. exact b. }
  assert (h25: In 25 p).
  { destruct (demand p ok h 23 29 31 [25] ltac:(vm_compute;reflexivity)) as [i [m b]].
    destruct m as [<- | []]. exact b. }
  assert (h26: In 26 p).
  { destruct (demand p ok h 23 29 31 [26] ltac:(vm_compute;reflexivity)) as [i [m b]].
    destruct m as [<- | []]. exact b. }
  assert (h27: In 27 p).
  { destruct (demand p ok h 23 29 31 [27] ltac:(vm_compute;reflexivity)) as [i [m b]].
    destruct m as [<- | []]. exact b. }
  assert (h29: In 29 p).
  { destruct (demand p ok h 23 31 25 [29] ltac:(vm_compute;reflexivity)) as [i [m b]].
    destruct m as [<- | []]. exact b. }
  assert (h31: In 31 p).
  { destruct (demand p ok h 23 29 25 [31] ltac:(vm_compute;reflexivity)) as [i [m b]].
    destruct m as [<- | []]. exact b. }
  assert (h32: In 32 p).
  { destruct (demand p ok h 23 29 31 [32] ltac:(vm_compute;reflexivity)) as [i [m b]].
    destruct m as [<- | []]. exact b. }
  assert (h34: In 34 p).
  { destruct (demand p ok h 23 29 31 [34] ltac:(vm_compute;reflexivity)) as [i [m b]].
    destruct m as [<- | []]. exact b. }
  destruct h22 as [a|a].
  - left. intros i m. unfold leftPanel in m. cbn [In] in m. intuition congruence.
  - right. intros i m. unfold rightPanel in m. cbn [In] in m. intuition congruence.
Qed.

Theorem criterion p : legal p -> (decodes p <-> covers p).
Proof. intro h. split;[intro D;apply (necessary _ h),implied,D|apply cover_ok]. Qed.

Theorem criterion_actual p : legal p -> (identifies p <-> covers p).
Proof. intro h. split;[apply (necessary _ h)|intro b;apply implied,cover_ok,b]. Qed.

Theorem price p : legal p -> identifies p -> (9<=length p)%nat.
Proof.
  intros ok h. destruct (necessary _ ok h) as [a|a].
  - assert (nd:NoDup leftPanel) by (unfold leftPanel;repeat constructor;cbn;lia).
    exact (NoDup_incl_length nd a).
  - assert (nd:NoDup rightPanel) by (unfold rightPanel;repeat constructor;cbn;lia).
    exact (NoDup_incl_length nd a).
Qed.
Theorem lower : decodes leftPanel /\ decodes rightPanel.
Proof. split;apply cover_ok;[left|right];apply incl_refl. Qed.

Theorem without_last p : legal p -> ~In 34 p -> ~identifies p.
Proof.
  intros ok no h. apply no. destruct (necessary _ ok h) as [l|l];
  apply l;cbn;tauto.
Qed.
