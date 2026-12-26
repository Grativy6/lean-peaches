From Stdlib Require Import Arith Bool Lia.
Require Import RunNames Printer Overlap.

Definition xorB (x y : bool) := xorb x y.
Definition select (w x y : bool) := if w then x else y.
Definition ifPlan (b : bool) (x y : Plan) := if b then x else y.
Fixpoint relay (proj : Profile -> Profile) (n : nat) (finish : Profile -> Plan) : Plan :=
  match n with
  | 0 => finish empty
  | S k => askA (fun x => proj x k)
     (fun v => relay proj k (fun z => finish (replaceAt z k v)))
  end.

Definition Scoped : nat -> Plan -> Prop :=
fun n t => allProfile (fun a => allProfile (fun b => allProfile (fun c => allProfile (fun d =>
  implies (Target n a c) (implies (Target n b d)
    (eqN (path t a b) (path t c d)))))))
.

Definition Another : nat -> Plan -> Profile -> Profile -> Prop :=
fun n t a b => someProfile (fun c => someProfile (fun d =>
  both (eqN (path t a b) (path t c d)) (deny (both (Target n a c) (Target n b d)))))
.

Definition Always : nat -> Plan -> Prop :=
fun n t => allProfile (fun a => allProfile (fun b =>
  implies (eqB (clear n a b) lit) (Another n t a b)))
.

Definition Protect : nat -> Plan -> Prop :=
fun n t => both (Correct n t) (both (Scoped n t) (Always n t))
.

Definition CanProtect : nat -> nat -> Prop :=
fun n bits => somePlan (fun t => both (leN (depth t) bits) (Protect n t))
.

Definition Mask : nat -> Profile -> Profile :=
fun k a i => xorB (a i) (a k)
.

Definition Rebuild : nat -> Profile -> bool -> Profile :=
fun k z v i => select (sameN i k) v (xorB (z i) v)
.

Definition LastTwo : nat -> Profile -> Plan :=
fun k z => ifPlan (clear k z full)
  (askB (fun b => clear (successor k) full b) (fun noTerms =>
    ifPlan noTerms (leaf lit) (askA (fun a => notB (a k)) (fun bit => leaf bit))))
  (askA (fun a => a k) (fun v =>
    askB (clear (successor k) (Rebuild k z v)) (fun bit => leaf bit)))
.

Definition Covers : nat -> Plan :=
fun k => relay (Mask k) k (LastTwo k)
.

Definition RebuildLaw : Prop :=
allN (fun k => allProfile (fun a => allProfile (fun z => implies (Target k z (Mask k a))
  (Target (successor k) (Rebuild k z (a k)) a))))
.

Definition ValidLaw : Prop :=
allN (fun k => both (Correct (successor k) (Covers k)) (Scoped (successor k) (Covers k)))
.

Definition ShortLaw : Prop :=
allN (fun k => leN (depth (Covers k)) (successor (successor k)))
.

Definition PrivacyLaw : Prop :=
allN (fun k => Always (successor (successor k)) (Covers (successor k)))
.

Definition LimitLaw : Prop :=
allN (fun n => allPlan (fun t => implies (Correct n t)
  (both (allProfile (fun a => allProfile (fun b =>
      implies (eqN (path t full empty) (path t a b)) (Target n b empty))))
    (allProfile (fun a => allProfile (fun b =>
      implies (eqN (path t empty full) (path t a b)) (Target n a empty)))))))
.

Definition SmallLaw : Prop :=
allPlan (fun t => both (deny (Protect zero t)) (deny (Protect one t)))
.

Definition ExactLaw : Prop :=
allN (fun n => allN (fun b =>
  iffP (CanProtect n b) (both (leN two n) (ltN n b))))
.

Definition DeskLaw : Prop :=
both (CanProtect seventeen (successor seventeen)) (deny (CanProtect seventeen seventeen))
.

Theorem rebuild_law : RebuildLaw.
Proof.
  intros k a z e i hi. unfold successor,ltN in hi.
  unfold eqB,Rebuild,sameN,select.
  destruct (Nat.eqb i k) eqn:x.
  - apply Nat.eqb_eq in x. now subst i.
  - apply Nat.eqb_neq in x. rewrite (e i ltac:(unfold ltN;lia)).
    unfold Mask. destruct (a i),(a k);reflexivity.
Qed.

Lemma flip (x y : bool) : xorB (negb x) (negb y)=xorB x y.
Proof. destruct x,y;reflexivity. Qed.

Lemma steady k a z (p : Target k z (Mask k a))
    (h : clear k z full=true) i (hi : i<S k) : a i=a k.
Proof.
  destruct (Nat.eq_dec i k) as [e|ne];[now subst|].
  assert (lt : i<k) by lia.
  assert (w : xorB (a i) (a k)<>true).
  { intro c. pose proof (proj1 (check_law k z full) h i lt (eq_trans (p i lt) c)) as bad.
    discriminate. }
  destruct (a i),(a k); first [reflexivity|elim (w eq_refl)].
Qed.

Lemma equal_clear n a b c d (e : Target n a c) (f : Target n b d) : clear n a b=clear n c d.
Proof.
  induction n as [|n ih];[reflexivity|].
  cbn [clear]. rewrite (e n (Nat.lt_succ_diag_r _)),(f n (Nat.lt_succ_diag_r _)).
  rewrite ih;try reflexivity;intros i h;first [apply e|apply f];unfold ltN in *;lia.
Qed.

Lemma same n a : Target n a a.
Proof. intros i hi. reflexivity. Qed.

Lemma zero_left n b : clear n empty b=true.
Proof. apply (proj2 (check_law _ _ _)). intros i hi e. discriminate. Qed.

Lemma done_right n a : clear n a empty=true.
Proof. apply (proj2 (check_law _ _ _)). intros i hi e. reflexivity. Qed.

Lemma clean n b : clear n full b=true <-> Target n b empty.
Proof.
  split.
  - intros h i hi. exact (proj1 (check_law _ _ _) h i hi eq_refl).
  - intro t. apply (proj2 (check_law _ _ _)). intros i hi _. exact (t i hi).
Qed.

Lemma extend k z x (e : Target k z x) : Target (S k) (replaceAt z k (x k)) x.
Proof.
  intros i hi. unfold eqB,replaceAt. destruct (Nat.eq_dec i k).
  - now subst i.
  - apply e. unfold ltN in *. lia.
Qed.

Lemma relay_answer f k finish a b v
    (h : forall z, Target k z (f a) -> outcome (finish z) a b=v) :
    outcome (relay f k finish) a b=v.
Proof.
  revert finish h. induction k as [|k ih]; intros finish h.
  - apply h. intros i hi. unfold ltN in hi. lia.
  - cbn [relay outcome]. apply ih. intros z p. apply h. exact (extend _ _ _ p).
Qed.

Lemma relay_same f k finish a b c d (e : Target k (f a) (f c))
    (h : forall z, Target k z (f a) -> path (finish z) a b=path (finish z) c d) :
    path (relay f k finish) a b=path (relay f k finish) c d.
Proof.
  revert finish e h. induction k as [|k ih];intros finish e h.
  - apply h. intros i hi. unfold ltN in hi. lia.
  - cbn [relay path]. pose proof (e k (Nat.lt_succ_diag_r _)) as u.
    pose proof (f_equal (fun v => fun z => finish (replaceAt z k v)) u) as eq.
    cbv beta in eq. rewrite <- eq,<-u.
    rewrite ih;[reflexivity|intros i hi;apply e;unfold ltN in *;lia|].
    intros z p. apply h. exact (extend _ _ _ p).
Qed.

Theorem valid_law : ValidLaw.
Proof.
  intro k. split.
  - intros a b. unfold eqB,Covers. apply relay_answer. intros z p.
    unfold LastTwo,ifPlan. destruct (clear k z full) eqn:h.
    + cbn [outcome].
      assert (t : Target (successor k) a (fun _ => a k))
        by (intros i hi;exact (steady k a z p h i hi)).
      rewrite (equal_clear _ _ _ _ _ t (same _ b)).
      destruct (a k) eqn:v.
      * change (outcome (if clear (successor k) full b then leaf lit else
          askA (fun a => notB (a k)) (fun bit => leaf bit)) a b=clear (successor k) full b).
        destruct (clear (successor k) full b); [reflexivity|].
        cbn [outcome]. now rewrite v.
      * assert (clr : clear (successor k) (fun _ => false) b = true) by apply zero_left. rewrite clr.
        destruct (clear (successor k) full b); [reflexivity|].
        cbn [outcome]. now rewrite v.
    + exact (equal_clear _ _ _ _ _ (rebuild_law k a z p) (same _ b)).
  - intros a b c d h g.
    pose proof (h k (Nat.lt_succ_diag_r k)) as v.
    apply relay_same.
    + intros i hi. unfold eqB,Mask.
      rewrite (h i ltac:(unfold ltN,successor in *;lia)),v. reflexivity.
    + intros z _. unfold LastTwo,ifPlan.
      destruct (clear k z full).
      * cbn [path]. rewrite (equal_clear (successor k) full b full d (same _ _) g).
        destruct (clear (successor k) full d);[reflexivity|].
        cbn [path]. now rewrite v.
      * cbn [path]. rewrite v,(equal_clear _ (Rebuild k z (c k)) b _ d (same _ _) g).
        reflexivity.
Qed.

Lemma relay_depth k f finish (h : forall z,depth (finish z)<=2) :
  depth (relay f k finish)<=k+2.
Proof.
  revert finish h. induction k as [|k ih];intros finish h.
  - apply h.
  - pose proof (ih (fun z => finish (replaceAt z k true)) (fun _ => h _)) as a.
    pose proof (ih (fun z => finish (replaceAt z k false)) (fun _ => h _)) as b.
    cbn [relay depth]. lia.
Qed.

Theorem short_law : ShortLaw.
Proof.
  intro k. unfold leN,successor,Covers.
  replace (S (S k)) with (k+2) by lia. apply relay_depth.
  intro z. unfold LastTwo,ifPlan. destruct (clear k z full);reflexivity.
Qed.

Lemma different_reply n a b (proper : ~Target n a full) :
    exists d, clear n a d=true /\ ~Target n b d.
Proof.
  destruct (clear n full b) eqn:blank.
  - apply clean in blank. exists (invert a). split;[apply summary_law|].
    intro eq. apply proper. intros i hi.
    assert (bad : negb (a i)=false) by exact (eq_trans (eq_sym (eq i hi)) (blank i hi)).
    unfold eqB,full. destruct (a i);[reflexivity|discriminate].
  - exists empty. split;[apply done_right|]. intro e.
    rewrite (proj2 (clean n b) e) in blank. discriminate.
Qed.

Theorem privacy_law : PrivacyLaw.
Proof.
  intros m a b ok.
  set (k:=successor m). set (n:=successor k).
  change (clear n a b=true) in ok.
  change (Another n (Covers k) a b).
  assert (classEq : forall z,Target k z (Mask k a) ->
      clear k z full=clear k (Mask k a) full)
     by (intros z p;exact (equal_clear _ _ _ _ _ p (same _ _))).
  destruct (clear k (Mask k a) full) eqn:h.
  - destruct (clear n full b) eqn:y.
    + exists (invert a),b. split.
      * apply relay_same.
        -- intros i _. exact (eq_sym (flip (a i) (a k))).
        -- intros z p. unfold LastTwo,ifPlan. rewrite (classEq z p).
           cbn [path]. unfold n in y. rewrite y. reflexivity.
      * intros [w _]. assert (e : a 0=negb (a 0)) by exact (w 0 (Nat.lt_0_succ _)).
        destruct (a 0);discriminate.
    + set (d := fun i => if Nat.eq_dec i 0 then negb (b 0) else true).
      assert (q : clear n full d=false).
      { destruct (clear n full d) eqn:g;[|reflexivity].
        pose proof (proj1 (clean n d) g 1 ltac:(unfold n,k,ltN,successor;lia)) as wrong.
        discriminate. }
      exists a,d. split.
      * apply relay_same;[apply same|]. intros z p. unfold LastTwo,ifPlan.
        rewrite (classEq z p). cbn [path]. unfold n in y,q. rewrite y,q. reflexivity.
      * intros [_ w]. assert (e : b 0=negb (b 0)) by exact (w 0 (Nat.lt_0_succ _)).
        destruct (b 0);discriminate.
  - assert (proper : ~Target n a full).
    { intro t.
      assert (q : Target k (Mask k a) empty).
      { intros i hi. unfold eqB,Mask. rewrite (t i (Nat.lt_lt_succ_r _ _ hi)),(t k (Nat.lt_succ_diag_r _)).
        reflexivity. }
      pose proof (classEq empty (fun i hi => eq_sym (q i hi))) as v.
      rewrite zero_left in v. discriminate. }
    destruct (different_reply n a b proper) as [d [e u]].
    exists a,d. split.
    + apply relay_same;[apply same|]. intros z p.
      unfold LastTwo,ifPlan. rewrite (classEq z p). cbn [path].
      unfold n in e,ok. rewrite (equal_clear _ _ _ _ _ (rebuild_law k a z p) (same _ b)),
        (equal_clear _ _ _ _ _ (rebuild_law k a z p) (same _ d)),ok,e. reflexivity.
    + intros [_ w]. exact (u w).
Qed.

Theorem limit_law : LimitLaw.
Proof.
  intros n t h. split.
  - intros a b e. pose proof (proj1 (rectangle_law _ _ _ _ _ e)) as p.
    pose proof (eq_trans (h full empty) (done_right n full)) as yes.
    pose proof (proj2 (rectangle_law _ _ _ _ _ p)) as v.
    exact (proj1 (clean _ _) (eq_trans (eq_sym (h full b)) (eq_trans v yes))).
  - intros a b e. pose proof (proj1 (rectangle_law _ _ _ _ _ (eq_sym e))) as p.
    pose proof (eq_trans (h empty full) (zero_left n full)) as yes.
    pose proof (proj2 (rectangle_law _ _ _ _ _ (eq_trans p (eq_sym e)))) as v.
    pose proof (proj1 (check_law n a full) (eq_trans (eq_sym (h a full)) (eq_trans v yes))) as ok.
    intros i hi. unfold eqB,empty. destruct (a i) eqn:r;[|reflexivity].
    pose proof (ok i hi r) as bad. discriminate.
Qed.

Lemma singleton x y (e : x 0=y 0) : Target one x y.
Proof.
  intros i hi. change (i<1) in hi. assert (i=0) by lia. now subst.
Qed.

Theorem small_law : SmallLaw.
Proof.
  intro t. split.
  - intros [_ [_ room]]. destruct (room empty empty eq_refl) as [c [d [_ ne]]].
    apply ne. split;intros i hi;unfold ltN,zero in hi;lia.
  - intros [h [scope room]].
    destruct (room full empty eq_refl) as [a [b [e ne]]].
    destruct (room empty full eq_refl) as [c [d [f nf]]].
    pose proof (proj1 (limit_law _ _ h) a b e) as y.
    pose proof (proj2 (limit_law _ _ h) c d f) as z.
    assert (q : Target one a empty).
    { destruct (a 0) eqn:u;[|exact (singleton a empty u)].
      elim (ne (conj (singleton full a (eq_sym u)) (fun i hi => eq_sym (y i hi)))). }
    assert (r : Target one d empty).
    { destruct (d 0) eqn:u;[|exact (singleton d empty u)].
      elim (nf (conj (fun i hi => eq_sym (z i hi)) (singleton full d (eq_sym u)))). }
    pose proof (eq_trans e (scope _ _ _ _ q y)) as x.
    pose proof (eq_trans f (scope _ _ _ _ z r)) as v.
    pose proof (proj1 (limit_law _ _ h) empty full (eq_trans x (eq_sym v)) 0
      (Nat.lt_succ_diag_r 0)) as bad.
    discriminate.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros n b. split.
  - intros [t [d h]]. destruct n as [|[|m]].
    + elim (proj1 (small_law t) h).
    + elim (proj2 (small_law t) h).
    + split; [unfold leN,two;lia|].
      apply (proj1 (cost_law (S m) b)). exists t. exact (conj d (proj1 h)).
  - intros [low hi]. unfold leN,two in low. destruct n as [|[|m]];try lia.
    exists (Covers (S m)). split.
    + exact (Nat.le_trans _ _ _ (short_law (S m)) hi).
    + exact (conj (proj1 (valid_law _)) (conj (proj2 (valid_law _)) (privacy_law m))).
Qed.

Theorem desk_law : DeskLaw.
Proof.
  split.
  - apply (proj2 (exact_law _ _)). unfold both,leN,ltN,successor,two,seventeen. lia.
  - intro h. exact (Nat.lt_irrefl 17 (proj2 (proj1 (exact_law _ _) h))).
Qed.
