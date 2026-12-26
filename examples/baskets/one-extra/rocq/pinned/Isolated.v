From Stdlib Require Import Arith Lia.
Require Import RunNames.

Definition Policy := nat -> nat -> nat.
Definition allPolicy (p : Policy -> Prop) := forall f, p f.
Definition somePolicy (p : Policy -> Prop) := exists f, p f.
Definition either (p q : Prop) := p \/ q.
Definition mulN (x y : nat) := x*y.
Definition subN (x y : nat) := x-y.
Definition maxN (x y : nat) := Nat.max x y.
Definition half (r : nat) := r/2.
Definition spare (r : nat) := r mod 2.
Definition early (i h : nat) := Nat.ltb i h.
Definition nine := 9.
Definition eight := 8.
Definition ten := 10.

Definition Cost : nat -> nat -> nat :=
fun p r => choose (sameN p zero) zero
  (maxN r (addN (mulN (half r) p) (spare r)))
.

Definition Together : nat -> nat -> nat -> nat -> nat -> Prop :=
fun r d i e j => both (ltN i r) (both (ltN j r)
  (either (eqN d e) (leN (addN (successor i) (successor j)) r)))
.

Definition Scope : nat -> nat -> nat -> Policy -> Prop :=
fun p r m f => allN (fun d => allN (fun i => implies (ltN d p)
  (implies (ltN i r) (ltN (f d i) m))))
.

Definition Sound : nat -> nat -> Policy -> Prop :=
fun p r f => allN (fun d => allN (fun i => allN (fun e => allN (fun j =>
  implies (ltN d p) (implies (ltN e p) (implies (Together r d i e j)
    (implies (eqN (f d i) (f e j)) (both (eqN d e) (eqN i j)))))))))
.

Definition Possible : nat -> nat -> nat -> Prop :=
fun p r m => somePolicy (fun f => both (Scope p r m f) (Sound p r f))
.

Definition Next : nat -> nat -> nat :=
fun p d => choose (sameN (successor d) p) zero (successor d)
.

Definition Pack : nat -> nat -> nat -> nat :=
fun p i d => addN (mulN i p) d
.

Definition Mirror : nat -> nat -> Policy :=
fun p r d i => choose (early i (half r)) (Pack p i d)
  (choose (early i (addN (half r) (spare r))) (mulN (half r) p)
    (Pack p (subN r (successor i)) (Next p d)))
.

Definition Assign : nat -> nat -> Policy :=
fun p r d i => choose (sameN p one) i (Mirror p r d i)
.

Definition RotateLaw : Prop :=
allN (fun p => allN (fun d => allN (fun e => implies (leN two p)
  (implies (ltN d p) (implies (ltN e p)
    (both (both (ltN (Next p d) p) (neN (Next p d) d))
      (implies (eqN (Next p d) (Next p e)) (eqN d e))))))))
.

Definition LowerLaw : Prop :=
allN (fun p => allN (fun r => allN (fun m => implies (Possible p r m) (leN (Cost p r) m))))
.

Definition RangeLaw : Prop :=
allN (fun p => allN (fun r => Scope p r (Cost p r) (Assign p r)))
.

Definition FrontierLaw : Prop :=
allN (fun p => allN (fun r => allN (fun d => allN (fun i => allN (fun e => allN (fun j =>
  implies (ltN d p) (implies (ltN e p) (implies (ltN i r) (implies (ltN j r)
    (implies (eqN (Assign p r d i) (Assign p r e j))
      (either (both (eqN d e) (eqN i j))
        (both (neN d e) (eqN (addN (successor i) (successor j)) (successor r))))))))))))))
.

Definition SoundLaw : Prop :=
allN (fun p => allN (fun r => Sound p r (Assign p r)))
.

Definition ExactLaw : Prop :=
allN (fun p => allN (fun r => allN (fun m => iffP (Possible p r m) (leN (Cost p r) m))))
.

Definition LimitLaw : Prop :=
allN (fun p => allN (fun r => implies (leN two p) (implies (leN two r)
  (deny (Sound p (successor r) (Assign p r))))))
.

Definition DeskLaw : Prop :=
both (both (eqN (Cost four nine) seventeen)
  (both (Possible four nine (power five)) (deny (Possible four nine (power four)))))
  (both (eqN (Assign four nine zero eight) (Assign four nine one zero))
    (both (deny (Together nine zero eight one zero)) (Together ten zero eight one zero)))
.

Theorem rotate_law : RotateLaw.
Proof.
  intros p d e lo hd he.
  unfold both,Next,ltN,neN,implies,eqN,choose,sameN,successor,zero.
  unfold leN,two,ltN in *.
  destruct (Nat.eqb (S d) p) eqn:x,(Nat.eqb (S e) p) eqn:y;
    (apply Nat.eqb_eq in x || apply Nat.eqb_neq in x);
    (apply Nat.eqb_eq in y || apply Nat.eqb_neq in y);lia.
Qed.

Lemma half_info r : r = half r + half r + spare r /\ spare r<=1.
Proof.
  unfold half,spare.
  pose proof (Nat.div_mod r 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound r 2 ltac:(lia)). lia.
Qed.

Lemma room p i d h (a : i<h) (b : d<p) : Pack p i d < h*p.
Proof. unfold Pack,addN,mulN. nia. Qed.

Lemma clash p i j d e (hd : d<p) (he : e<p) (eq : Pack p i d=Pack p j e) :
    i=j /\ d=e.
Proof.
  destruct (Nat.lt_trichotomy i j) as [h|[h|h]].
  - pose proof (room p i d j h hd). unfold Pack,mulN,addN in *. lia.
  - subst. unfold Pack,mulN,addN in *. lia.
  - pose proof (room p j e i h he). unfold Pack,mulN,addN in *. lia.
Qed.

Lemma slot_rank p r i (hp : 0<p) (bound : i < half r*p + spare r) :
    i/p<r /\ (i/p<half r \/ (spare r=1 /\ i=half r*p /\ i/p=half r)).
Proof.
  pose proof (half_info r).
  destruct (Nat.lt_ge_cases i (half r*p)) as [a|a].
  - assert (i/p<half r) by (apply Nat.Div0.div_lt_upper_bound;nia).
    lia.
  - assert (i=half r*p) by lia. subst i.
    rewrite Nat.div_mul by lia. lia.
Qed.

Lemma clique p r m (hp : 0<p) f (fits : Scope p r m f) (ok : Sound p r f) :
    half r*p+spare r<=m.
Proof.
  set (tag:=fun i => f (i mod p) (i/p)).
  apply (proj1 (capacity_law _ _)). exists tag. split.
  - intros i hi. exact (fits _ _ (Nat.mod_upper_bound i p ltac:(lia)) (proj1 (slot_rank p r i hp hi))).
  - apply (proj2 (label_law _ _)). intros i j boundI boundJ eq.
    destruct (slot_rank p r i hp boundI) as [u a].
    destruct (slot_rank p r j hp boundJ) as [v b].
    assert (together : Together r (i mod p) (i/p) (j mod p) (j/p)).
    { split; [exact u|]. split; [exact v|].
      pose proof (half_info r). unfold either,eqN,leN,addN,successor.
      destruct a as [a|[s [x w]]],b as [b|[s' [y w']]];try lia.
      left. rewrite x,y. reflexivity. }
    destruct (ok _ _ _ _ (Nat.mod_upper_bound i p ltac:(lia))
       (Nat.mod_upper_bound j p ltac:(lia)) together eq) as [d k].
    unfold eqN in d,k |- *.
    pose proof (Nat.div_mod i p ltac:(lia)) as t.
    rewrite d,k in t. rewrite t at 1. symmetry. apply Nat.div_mod. lia.
Qed.

Theorem lower_law : LowerLaw.
Proof.
  intros p r m [f [fits ok]].
  unfold leN,Cost,choose,sameN,zero,addN,mulN,maxN.
  destruct (Nat.eqb p 0) eqn:h;[lia|].
  apply Nat.eqb_neq in h. assert (hp : 0<p) by lia.
  apply Nat.max_lub.
  - apply (proj1 (capacity_law _ _)). exists (f 0). split.
    + intros i hi. exact (fits _ _ hp hi).
    + apply (proj2 (label_law _ _)).
      intros i j a b e. exact (proj2 (ok 0 i 0 j hp hp (conj a (conj b (or_introl eq_refl))) e)).
  - exact (clique _ _ _ hp f fits ok).
Qed.

Lemma shape p r d i (hp : 2<=p) (hi : i<r) :
    (i<half r /\ Assign p r d i=Pack p i d) \/
    (i=half r /\ spare r=1 /\ Assign p r d i=half r*p) \/
    (r-S i<half r /\ Assign p r d i=Pack p (r-S i) (Next p d)).
Proof.
  pose proof (half_info r).
  unfold Assign,Mirror,choose,sameN,one,early,subN,successor,addN,mulN.
  rewrite (proj2 (Nat.eqb_neq p 1) ltac:(lia)).
  destruct (Nat.ltb i (half r)) eqn:u.
  - left. now rewrite <- Nat.ltb_lt.
  - apply Nat.ltb_ge in u. right.
    destruct (Nat.ltb i (half r+spare r)) eqn:v.
    + apply Nat.ltb_lt in v. left. lia.
    + apply Nat.ltb_ge in v. right. split;[lia|reflexivity].
Qed.

Theorem range_law : RangeLaw.
Proof.
  intros p r d i hd hi. unfold ltN in *.
  unfold Cost,choose,sameN,zero,maxN,addN,mulN.
  rewrite (proj2 (Nat.eqb_neq p 0) ltac:(lia)).
  destruct (Nat.eq_dec p 1) as [solo|multi].
  - subst p. change (i<Nat.max r (half r * 1 + spare r)). lia.
  - assert (hp : 2<=p) by lia.
    destruct (shape p r d i hp hi) as [[s e]|[[_ [s e]]|[s e]]];rewrite e.
    + pose proof (room _ _ _ _ s hd). lia.
    + lia.
    + pose proof (proj1 (proj1 (rotate_law p d d hp hd hd))) as v.
      pose proof (room _ _ _ _ s v). lia.
Qed.

Theorem frontier_law : FrontierLaw.
Proof.
  intros p r d i e j hd he hi hj eq.
  unfold ltN,eqN in *. unfold either,both,eqN,neN,addN,successor.
  destruct (Nat.eq_dec p 1) as [solo|multi].
  - subst p. change (i=j) in eq. lia.
  - assert (hp : 2<=p) by lia.
    destruct (rotate_law p d e hp hd he) as [[u ne] inj].
    destruct (proj1 (rotate_law p e e hp he he)) as [v nf].
    unfold ltN in u,v. unfold neN in ne,nf.
    pose proof (half_info r).
    destruct (shape p r d i hp hi) as [[a b]|[[a [c b]]|[a b]]];
      destruct (shape p r e j hp hj) as [[s t]|[[s [k t]]|[s t]]];
      rewrite b,t in eq.
    + pose proof (clash _ _ _ _ _ hd he eq). lia.
    + pose proof (room _ _ _ _ a hd). lia.
    + pose proof (clash _ _ _ _ _ hd v eq). lia.
    + pose proof (room _ _ _ _ s he). lia.
    + lia.
    + pose proof (room _ _ _ _ s v). lia.
    + pose proof (clash _ _ _ _ _ u he eq). lia.
    + pose proof (room _ _ _ _ a u). lia.
    + destruct (clash _ _ _ _ _ u v eq) as [z g].
      assert (d=e) by exact (inj g). lia.
Qed.

Theorem sound_law : SoundLaw.
Proof.
  intros p r d i e j hd he [hi [hj co]] eq.
  destruct (frontier_law p r d i e j hd he hi hj eq) as [same|[ne late]].
  - exact same.
  - unfold either,eqN,leN,addN,successor,neN in ne,late,co. lia.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros p r m. split;[exact (lower_law p r m)|].
  intro h. exists (Assign p r). split; [|exact (sound_law _ _)].
  intros d i hd hi. exact (Nat.lt_le_trans _ _ _ (range_law _ _ _ _ hd hi) h).
Qed.

Theorem limit_law : LimitLaw.
Proof.
  intros p r hp hr larger. unfold two,leN in hp,hr.
  pose proof (half_info r).
  assert (a : Assign p r 1 0=Pack p 0 1).
  { unfold Assign,Mirror,choose,sameN,one,early.
    rewrite (proj2 (Nat.eqb_neq p 1) ltac:(lia)).
    rewrite (proj2 (Nat.ltb_lt 0 (half r)) ltac:(lia)). reflexivity. }
  assert (b : Assign p r 0 (r-1)=Pack p 0 1).
  { assert (x : Next p 0=1).
    { unfold Next,choose,sameN,successor. rewrite (proj2 (Nat.eqb_neq 1 p) ltac:(lia)). reflexivity. }
    unfold Assign,Mirror,choose,sameN,one,subN,successor,addN,early.
    rewrite (proj2 (Nat.eqb_neq p 1) ltac:(lia)),(proj2 (Nat.ltb_ge (r-1) (half r)) ltac:(lia)),
      (proj2 (Nat.ltb_ge (r-1) (half r+spare r)) ltac:(lia)),x.
    replace (r-S(r-1)) with 0 by lia. reflexivity. }
  assert (co : Together (successor r) 0 (r-1) 1 0).
  { unfold Together,both,either,eqN,ltN,leN,successor,addN. lia. }
  pose proof (proj1 (larger 0 (r-1) 1 0 ltac:(unfold ltN;lia) hp co (eq_trans b (eq_sym a)))).
  discriminate.
Qed.

Theorem desk_law : DeskLaw.
Proof.
  split.
  - split; [reflexivity|]. split.
    + apply (proj2 (exact_law _ _ _)). change (17<=32). lia.
    + intro h. pose proof (proj1 (exact_law _ _ _) h) as bad. change (17<=16) in bad. lia.
  - split; [reflexivity|].
    unfold both,deny,Together,either,both,ltN,leN,successor,addN,eqN,nine,ten,eight,zero,one. lia.
Qed.
