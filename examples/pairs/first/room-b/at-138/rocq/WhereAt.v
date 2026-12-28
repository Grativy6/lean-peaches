(* The output is a depth, under the promise that some loss occurs at 138. *)
From Stdlib Require Import Arith List Bool ZArith Lia.
Require Adaptive DepthWords AtCenter.
Import ListNotations.
Import Adaptive.
Open Scope nat_scope.

Definition atLoss x q := 8<=q /\ AtCenter.reports x q 2.

Lemma matchesWord x q : atLoss x q <->
  exists a,In a DepthWords.book /\ DepthWords.whenAt a=q /\
    DepthWords.hits (Z.of_nat x) a=true.
Proof.
  split.
  - intros [h u]. apply (marks _ _ h) in u. unfold DepthWords.marked in u.
    apply existsb_exists in u as [a [m p]]. apply andb_true_iff in p as [z w].
    apply Nat.eqb_eq in z. exists a;auto.
  - intros [a [m [z w]]].
    assert (h:forallb (fun a=>Nat.leb 8 (DepthWords.whenAt a)) DepthWords.book=true)
      by reflexivity.
    rewrite forallb_forall in h. specialize (h a m);apply Nat.leb_le in h.
    subst q. split;[assumption|]. apply (marks _ _ h).
    unfold DepthWords.marked. apply existsb_exists. exists a. now rewrite Nat.eqb_refl,w.
Qed.

Definition sees l x y := forall i, In i l -> bit i x=bit i y.
Definition valid (s:nat->Prop) l :=
  forall x y,s x -> s y -> sees l x y -> forall q r,atLoss x q -> atLoss y r -> q=r.
Definition certain l x :=
  forall y,sees l x y -> forall q r,atLoss x q -> atLoss y r -> q=r.
Definition anyInput (_:nat) := True.

Inductive Can : (nat->Prop) -> nat -> Prop :=
| done (s:nat->Prop) d (h:valid s []) : Can s d
| ask (s:nat->Prop) d i
    (a:Can (fun x=>s x /\ bit i x=false) d)
    (b:Can (fun x=>s x /\ bit i x=true) d) : Can s (S d).

Lemma follow s d l (size:length l<=d) (h:valid s l) : Can s d.
Proof.
  revert s d size h. induction l as [|i l ih];intros s d size h;[apply done;auto|].
  destruct d as [|d];simpl in size;[lia|].
  assert (go:forall b,Can (fun x=>s x /\ bit i x=b) d).
  { intro b. apply ih;[lia|]. intros x y [a u] [c v] g.
    apply h;auto. intros j m. destruct m as [e|m];[subst;congruence|auto]. }
  apply (ask _ _ i);auto.
Qed.

Lemma track s d (h:Can s d) x (hx:s x) :
    exists l,length l<=d /\ forall y,s y -> sees l x y ->
    forall q r,atLoss x q -> atLoss y r -> q=r.
Proof.
  induction h as [s d h|s d i a ia b ib].
  - exists []. split;[simpl;lia|]. intros y sy. apply h;auto.
  - destruct (bit i x) eqn:e.
    + destruct (ib (conj hx eq_refl)) as [l [w c]].
      exists (i::l). split;[simpl;lia|]. intros y sy u.
      apply c;[split;[assumption|rewrite <-(u i);simpl;auto]|].
      intros j m. apply u;simpl;auto.
    + destruct (ia (conj hx eq_refl)) as [l [w c]].
      exists (i::l). split;[simpl;lia|]. intros y sy u.
      apply c;[split;[assumption|rewrite <-(u i);simpl;auto]|].
      intros j m. apply u;simpl;auto.
Qed.

Definition nine := [7;8;10;11;12;13;14;16;17].
Definition three := [7;8;9].
Definition ten := 9::nine.
Definition eleven := 0::ten.

Definition probe a i := Z.testbit (DepthWords.tail a) (Z.of_nat i).
Definition splits l a b := Nat.eqb (DepthWords.whenAt a) (DepthWords.whenAt b) ||
  existsb (fun i=>Nat.ltb i (DepthWords.width a) && Nat.ltb i (DepthWords.width b)
    && xorb (probe a i) (probe b i)) l.

Lemma readBit x a (u:DepthWords.hits (Z.of_nat x) a=true) i (h:i<DepthWords.width a) :
    probe a i=bit i x.
Proof.
  unfold DepthWords.hits in u. apply Z.eqb_eq in u.
  unfold probe,bit. rewrite <-u. apply Z.mod_pow2_bits_low;lia.
Qed.

Lemma audit p l (s:nat->Prop)
    (ok:forall x a,In a DepthWords.book -> DepthWords.hits (Z.of_nat x) a=true ->
      s x -> p a=true)
    (test:forallb (fun a => forallb (splits l a) (filter p DepthWords.book))
      (filter p DepthWords.book) = true) : valid s l.
Proof.
  intros x y sx sy e q r h t.
  apply matchesWord in h as [a [u [<- wa]]]. apply matchesWord in t as [b [v [<- wb]]].
  assert (aa:In a (filter p DepthWords.book)) by (apply filter_In;split;[assumption|apply (ok x);auto]).
  assert (bb:In b (filter p DepthWords.book)) by (apply filter_In;split;[assumption|apply (ok y);auto]).
  rewrite forallb_forall in test. specialize (test a aa). rewrite forallb_forall in test.
  specialize (test b bb). unfold splits in test. apply orb_true_iff in test as [z|z].
  - apply Nat.eqb_eq;auto.
  - apply existsb_exists in z as [i [m c]]. apply andb_true_iff in c as [c g].
    apply andb_true_iff in c as [w f]. apply Nat.ltb_lt in w. apply Nat.ltb_lt in f.
    rewrite (readBit x a wa i w),(readBit y b wb i f),(e i m),xorb_nilpotent in g.
    discriminate.
Qed.

Definition parity v a := Bool.eqb (probe a 0) v.

Lemma first x a (u:In a DepthWords.book) (w:DepthWords.hits (Z.of_nat x) a=true)
    v (e:bit 0 x=v) : parity v a=true.
Proof.
  assert (h:forallb (fun r=>Nat.ltb 0 (DepthWords.width r)) DepthWords.book=true)
    by reflexivity.
  rewrite forallb_forall in h. specialize (h a u);apply Nat.ltb_lt in h.
  unfold parity. apply Bool.eqb_true_iff. now rewrite (readBit x a w 0 h).
Qed.

Theorem menu : valid anyInput eleven.
Proof. apply (audit (fun _=>true));[auto|vm_compute;reflexivity]. Qed.
Theorem route : Can anyInput 10.
Proof.
  apply (ask _ _ 0).
  - apply (follow _ _ nine);[simpl;lia|]. apply (audit (parity false)).
    + intros x a u w [_ e]. exact (first _ _ u w _ e).
    + vm_compute;reflexivity.
  - apply (follow _ _ three);[simpl;lia|]. apply (audit (parity true)).
    + intros x a u w [_ e]. exact (first _ _ u w _ e).
    + vm_compute;reflexivity.
Qed.

Definition A := Z.to_nat 26589047229808068520014.
Definition U := Z.to_nat 1745151667409802762299.
Definition V := Z.to_nat 26589047229808068520507.
Definition W := Z.to_nat 1745151667409802762318.
Lemma at_word x q (h:8<=q) (m:DepthWords.marked (Z.of_nat x) q=true) :
    atLoss x q.
Proof. split;[assumption|apply (marks _ _ h);assumption]. Qed.
Ltac row_value := unfold A,U,V,W;rewrite ?turned, !Z2Nat.id by lia;vm_compute;reflexivity.
Ltac paid := apply at_word;[lia|row_value].

Lemma forceOne x q r i l (g:certain l x)
    (a:atLoss x q) (b:atLoss (turn i x) r) (u:q<>r) : In i l.
Proof.
  destruct (in_dec Nat.eq_dec i l) as [d|d];[assumption|].
  exfalso. apply u. apply (g (turn i x));[|exact a|exact b].
  intros j m. symmetry. apply outside. intro eq. subst;contradiction.
Qed.

Lemma mandatory l (g:certain l A) : incl nine l.
Proof.
  assert (w:forallb (fun i=>existsb (DepthWords.marked (Z.lxor
    26589047229808068520014 (DepthWords.size i))) [8;9;10;11;12;13]) nine=true)
    by (vm_compute;reflexivity).
  intros i t. rewrite forallb_forall in w. specialize (w i t).
  apply existsb_exists in w as [q [m h]]. simpl in m.
  apply (forceOne A 70 q i l g);[paid| |lia].
  apply at_word;[lia|]. unfold A. rewrite turned,Z2Nat.id by lia. exact h.
Qed.

Lemma more x y q r t l (g:certain l x)
    (a:atLoss x q) (b:atLoss y r) (u:q<>r) (n:NoDup t)
    (s:incl t l) (h:sees t x y) : S (length t)<=length l.
Proof.
  destruct (le_lt_dec (length l) (length t)) as [e|e];[|lia].
  apply (NoDup_length_incl n e) in s.
  exfalso. apply u. exact (g y (fun i m=>h i (s i m)) q r a b).
Qed.

Lemma localCost l (g:certain l A) : 10<=length l.
Proof.
  apply (more A V 70 9 nine l g).
  - paid.
  - paid.
  - discriminate.
  - repeat constructor;simpl;intuition discriminate.
  - exact (mandatory _ g).
  - intros i m. unfold bit,A,V. rewrite !Z2Nat.id by lia.
    simpl in m. repeat (destruct m as [<-|m];[vm_compute;reflexivity|]);contradiction.
Qed.

Theorem needTen d (p:Can anyInput d) : 10<=d.
Proof.
  destruct (track _ _ p A I) as [l [w h]].
  exact (Nat.le_trans _ _ _ (localCost l (fun y=>h y I)) w).
Qed.

Theorem needEleven l (g:valid anyInput l) : 11<=length l.
Proof.
  assert (a:certain l A) by (intros y;apply g;exact I).
  assert (b:certain l U) by (intros y;apply g;exact I).
  assert (r:In 9 l) by (apply (forceOne U 72 9 9 l b);[paid|paid|discriminate]).
  apply (more U W 72 10 ten l b).
  - paid.
  - paid.
  - discriminate.
  - repeat constructor;simpl;intuition discriminate.
  - apply incl_cons;[assumption|exact (mandatory _ a)].
  - intros i m. unfold bit,U,W. rewrite !Z2Nat.id by lia.
    simpl in m. repeat (destruct m as [<-|m];[vm_compute;reflexivity|]);contradiction.
Qed.
