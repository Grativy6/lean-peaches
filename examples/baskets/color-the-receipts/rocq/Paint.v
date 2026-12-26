From Stdlib Require Import Arith Bool Lia.
Require Import RunNames Retired.

Definition plus3 (a b : nat) := (a+b) mod 3.
Definition paintAt (i : nat) (v : bool) (x : Seen) : Seen :=
  fun j => if Nat.eq_dec j i then v else x j.
Definition face (k : nat) (v : bool) (c : Rule) : Rule := fun x => c (paintAt k v x).
Definition hop (a b : nat) := if Nat.eqb b ((a+1) mod 3) then 0 else 1.
Fixpoint walk (n : nat) (c : Rule) (x : Seen) : nat :=
  match n with
  | 0 => 0
  | S k => walk k (face k false c) x +
      (if x k then hop (face k false c x) (face k true c x) else 0)
  end.

Definition Award : nat -> Rule -> Prop :=
fun n f => both (eqN (f empty) zero) (UnitBound n f)
.

Definition Shade : nat -> Rule -> Rule :=
fun n f x => plus3 (count n x) (f x)
.

Definition Proper : nat -> Rule -> Prop :=
fun n c => both (allSeen (fun x => ltN (c x) three))
  (allSeen (fun x => allSeen (fun y => implies (Part n x y)
     (both (implies (eqN (count n x) (count n y)) (eqN (c x) (c y)))
           (implies (eqN (successor (count n x)) (count n y)) (neN (c x) (c y)))))))
.

Definition Pinned : nat -> Rule -> Prop :=
fun n c => both (eqN (c empty) zero) (Proper n c)
.

Definition Steps : nat -> Rule -> Rule -> Prop :=
fun n c f => allSeen (fun x => allSeen (fun y => implies (Part n x y)
  (both (implies (eqN (count n x) (count n y)) (eqN (f x) (f y)))
    (implies (eqN (successor (count n x)) (count n y))
      (eqN (f y) (addN (f x) (hop (c x) (c y))))))))
.

Definition Neighbor : nat -> nat -> Prop :=
fun a b => both (both (ltN a three) (ltN b three)) (neN a b)
.

Definition SquareLaw : Prop :=
allN (fun a => allN (fun b => allN (fun c => allN (fun d =>
  implies (Neighbor a b) (implies (Neighbor a c) (implies (Neighbor b d)
    (implies (Neighbor c d)
      (eqN (addN (hop a b) (hop b d)) (addN (hop a c) (hop c d))))))))))
.

Definition PaintLaw : Prop :=
allN (fun n => allRule (fun f => implies (Award n f)
  (both (Pinned n (Shade n f)) (Steps n (Shade n f) f))))
.

Definition WalkLaw : Prop :=
allN (fun n => allRule (fun c => implies (Proper n c)
  (both (Award n (walk n c)) (Steps n c (walk n c)))))
.

Definition RecoverLaw : Prop :=
allN (fun n => allRule (fun f => implies (Award n f)
  (allSeen (fun x => eqN (walk n (Shade n f) x) (f x)))))
.

Definition RestoreLaw : Prop :=
allN (fun n => allRule (fun c => implies (Pinned n c)
  (allSeen (fun x => eqN (Shade n (walk n c) x) (c x)))))
.

Definition GrantLaw : Prop :=
allN (fun n => allRule (fun c => implies (Pinned n c)
  (Ready n (walk n c) (Other n (walk n c)))))
.

Definition PolicyLaw : Prop :=
allN (fun n => allRule (fun a => allRule (fun b => implies (Ready n a b)
  (both (Pinned n (Shade n a))
    (allSeen (fun x => both (eqN (walk n (Shade n a) x) (a x))
      (eqN (Other n (walk n (Shade n a)) x) (b x))))))))
.

Lemma three_cases i (h : ltN i three) : i=0 \/ i=1 \/ i=2.
Proof. change (i<3) in h. lia. Qed.

Lemma stepFacts a b (h : Neighbor a b) :
  hop a b<=1 /\ (a+1+hop a b) mod 3=b.
Proof.
  destruct h as [[x y] ne]. unfold neN in ne.
  destruct (three_cases _ x) as [->|[->| ->]],(three_cases _ y) as [->|[->| ->]];
    try contradiction;vm_compute;lia.
Qed.

Theorem square_law : SquareLaw.
Proof.
  intros a b c d [[x y] ab] [[_ z] ac] [[_ w] bd] [_ cd].
  unfold neN in *. unfold eqN,addN.
  destruct (three_cases _ x) as [->|[->| ->]],(three_cases _ y) as [->|[->| ->]],
    (three_cases _ z) as [->|[->| ->]],(three_cases _ w) as [->|[->| ->]];
    first [contradiction|reflexivity].
Qed.

Lemma add_mod u v : (u+v) mod 3=(u mod 3+v) mod 3.
Proof. symmetry. apply Nat.Div0.add_mod_idemp_l. Qed.

Lemma shift_one u v (h : u<=v /\ v<=u+1) :
  u mod 3<> (S v) mod 3 /\ v=u+hop (u mod 3) ((S v) mod 3).
Proof.
  replace (S v) with (v+1) by lia.
  assert (m : u mod 3=0 \/ u mod 3=1 \/ u mod 3=2)
    by (pose proof (Nat.mod_upper_bound u 3 ltac:(lia));lia).
  assert (e : v=u \/ v=u+1) by lia.
  destruct e as [->| ->].
  - rewrite (add_mod u 1). destruct m as [->|[->| ->]];split;first [discriminate | change (u=u+0);lia].
  - replace (u+1+1) with (u+2) by lia. rewrite (add_mod u 2).
    destruct m as [->|[->| ->]];split;first [discriminate|reflexivity].
Qed.

Theorem paint_law : PaintLaw.
Proof.
  intros n f [base ok].
  assert (root : Shade n f empty=0) by (unfold Shade,plus3;rewrite blank,base;reflexivity).
  assert (same : forall x y, Part n x y -> count n x=count n y -> f x=f y).
  { intros x y p e. specialize (ok x y p). unfold both,leN,addN in ok. lia. }
  assert (step : forall x y, Part n x y -> S(count n x)=count n y ->
    Shade n f x<>Shade n f y /\ f y=f x+hop (Shade n f x) (Shade n f y)).
  { intros x y p h. specialize (ok x y p). unfold both,leN,addN in ok.
    destruct (shift_one (count n x+f x) (count n x+f y) ltac:(lia)) as [a b].
    unfold Shade,plus3. rewrite <- h,Nat.add_succ_l. split;[exact a|lia]. }
  split.
  - split;[exact root|]. split.
    + intro x. apply Nat.mod_upper_bound. discriminate.
    + intros x y p. split.
      * intro h. unfold eqN,Shade. rewrite (same x y p h),h. reflexivity.
      * intro h. exact (proj1 (step x y p h)).
  - intros x y p. split.
    + exact (same x y p).
    + intro h. exact (proj2 (step x y p h)).
Qed.

Lemma face_part n v x y (p : Part n x y) :
    Part (S n) (paintAt n v x) (paintAt n v y).
Proof.
  intros i hi. unfold implies,paintAt.
  destruct (Nat.eq_dec i n);[auto|apply p;unfold ltN in *;lia].
Qed.

Lemma same_count n x y (h : forall i,i<n -> x i=y i) : count n x=count n y.
Proof.
  induction n as [|k ih];[reflexivity|].
  cbn [count]. rewrite ih by (intros;apply h;lia). rewrite h by lia. reflexivity.
Qed.

Lemma face_count n b x :
  count (S n) (paintAt n b x)=count n x+(if b then 1 else 0).
Proof.
  cbn [count]. rewrite (same_count n (paintAt n b x) x).
  - unfold paintAt. now destruct (Nat.eq_dec n n).
  - intros i h. unfold paintAt. destruct (Nat.eq_dec i n);[lia|reflexivity].
Qed.

Lemma face_proper n c (ok : Proper (S n) c) v : Proper n (face n v c).
Proof.
  split; [intro x;apply (proj1 ok)|]. intros x y p.
  destruct (proj2 ok _ _ (face_part n v x y p)) as [e h].
  unfold implies,eqN,successor in e,h.
  rewrite !face_count in e,h. split.
  - intro t. apply e. unfold eqN in t. lia.
  - intro t. apply h. unfold eqN,successor in t. lia.
Qed.

Lemma vertical n x : Part (S n) (paintAt n false x) (paintAt n true x).
Proof.
  intros i _. unfold implies,paintAt. destruct (Nat.eq_dec i n);[discriminate|auto].
Qed.

Lemma self_face n x i : paintAt n (x n) x i=x i.
Proof.
  unfold paintAt. destruct (Nat.eq_dec i n); congruence.
Qed.

Lemma propagate n (P : Seen->Seen->Prop)
    (trans : forall x y z, P x y->P y z->P x z)
    (edge : forall x y,Part n x y->count n y<=count n x+1->P x y) :
    forall x y,Part n x y -> P x y.
Proof.
  revert P trans edge. induction n as [|n ih];intros P trans edge x y p.
  - apply edge; [assumption|cbn;lia].
  - assert (transfer : forall v a b, Part n a b -> P (paintAt n v a) (paintAt n v b)).
    { intros v a b sub. apply (ih (fun i j=>P (paintAt n v i) (paintAt n v j))).
      - intros i j k. apply trans.
      - intros i j h r. apply edge;[apply face_part;assumption|].
        rewrite !face_count. lia.
      - exact sub. }
    assert (h : Part n x y).
    { intros i hi. apply p. unfold ltN in *. lia. }
    assert (top : P (paintAt n false y) (paintAt n true y)).
    { apply edge;[apply vertical|]. rewrite !face_count. cbn. lia. }
    assert (left : P x (paintAt n (x n) x)).
    { apply edge.
      - intros i _. unfold implies. rewrite self_face. auto.
      - rewrite (same_count _ _ x (fun i _ => self_face n x i)). lia. }
    assert (right : P (paintAt n (y n) y) y).
    { apply edge.
      - intros i _. unfold implies. rewrite self_face. auto.
      - rewrite (same_count _ (paintAt n (y n) y) y (fun i _ => self_face n y i)). lia. }
    apply (trans _ _ _ left). eapply trans; [|exact right].
    pose proof (p n (Nat.lt_succ_diag_r n)) as e. unfold implies,eqB,lit in e.
    destruct (x n),(y n).
    + now apply transfer.
    + specialize (e eq_refl). discriminate.
    + exact (trans _ _ _ (transfer false x y h) top).
    + now apply transfer.
Qed.

Lemma alongside n c (ok : Proper (S n) c) x :
  Neighbor (face n false c x) (face n true c x).
Proof.
  split;[split;apply (proj1 ok)|].
  apply (proj2 (proj2 ok _ _ (vertical n x))). unfold eqN,successor.
  rewrite !face_count. cbn. lia.
Qed.

Lemma face_color n c (ok : Proper (S n) c) x : face n (x n) c x=c x.
Proof.
  apply (proj1 (proj2 ok (paintAt n (x n) x) x ltac:(intros i _; rewrite self_face; intro h; exact h))).
  apply same_count. intros. apply self_face.
Qed.

Lemma walk_steps n c (p : Proper n c) : Steps n c (walk n c).
Proof.
  revert c p. induction n as [|n ih]; intros c p x y inc.
  - split;intro h; [reflexivity|discriminate].
  - assert (sub : Part n x y).
    { intros i h. apply inc. unfold ltN in *. lia. }
    pose proof (less n _ _ sub) as le.
    pose proof (face_proper n c p false) as bot.
    pose proof (face_proper n c p true) as top.
    destruct (ih _ bot x y sub) as [e d].
    pose proof (face_color n c p x) as xx.
    pose proof (face_color n c p y) as yy.
    assert (bothFace : forall v,count n x=count n y -> face n v c x=face n v c y).
    { intros v h. exact (proj1 (proj2 (face_proper n c p v) x y sub) h). }
    pose proof (inc n (Nat.lt_succ_diag_r _)) as imp.
    unfold implies,both,eqN,addN,successor. cbn [count walk].
    destruct (x n) eqn:u,(y n) eqn:v.
    + split.
      * intro h. assert (z : count n x=count n y) by lia.
        rewrite (e z),(bothFace false z),(bothFace true z). reflexivity.
      * intro h. assert (g : successor (count n x)=count n y) by (unfold successor;lia).
        pose proof (square_law _ _ _ _ (conj (conj (proj1 bot x) (proj1 bot y))
           (proj2 (proj2 bot x y sub) g)) (alongside _ _ p x) (alongside _ _ p y)
           (conj (conj (proj1 top x) (proj1 top y)) (proj2 (proj2 top x y sub) g))) as sq.
        specialize (d g). unfold eqN,addN in sq,d.
        rewrite <- xx,<- yy,d. lia.
    + specialize (imp eq_refl). discriminate.
    + split;[lia|]. intro h. assert (z : count n x=count n y) by lia.
      rewrite (e z), <- (bothFace false z),xx,yy. lia.
    + rewrite !Nat.add_0_r,<- xx,<- yy. exact (conj e d).
Qed.

Lemma walk_empty n c : walk n c empty=0.
Proof.
  revert c. induction n as [|k ih];intro c; [reflexivity|]. cbn [walk empty]. now rewrite ih.
Qed.

Theorem walk_law : WalkLaw.
Proof.
  intros n c ok. pose proof (walk_steps n c ok) as steps.
  split; [split; [apply walk_empty|]|exact steps].
  refine (propagate n (fun x y => walk n c x<=walk n c y /\
    walk n c y+count n x<=walk n c x+count n y) _ _).
  - intros i j k p q. lia.
  - intros x y inc gap. pose proof (less _ _ _ inc) as l.
    destruct (Nat.eq_dec (count n x) (count n y)) as [e|ne].
    + pose proof (proj1 (steps x y inc) e) as z. unfold eqN in z. lia.
    + assert (g : successor (count n x)=count n y) by (unfold successor;lia).
      pose proof (proj2 (steps x y inc) g) as d. unfold eqN,addN in d.
      pose proof (stepFacts _ _ (conj (conj (proj1 ok x) (proj1 ok y))
        (proj2 (proj2 ok x y inc) g))) as z. lia.
Qed.

Theorem recover_law : RecoverLaw.
Proof.
  intros n f a. destruct (paint_law n f a) as [pin e].
  set (c:=Shade n f). destruct (walk_law n c (proj2 pin)) as [u d].
  assert (inc : forall x y, Part n x y -> f x+walk n c y=walk n c x+f y).
  { apply (propagate n (fun x y => f x+walk n c y=walk n c x+f y)).
    - intros;lia.
    - intros x y h gap. pose proof (less _ _ _ h) as l.
      destruct (Nat.eq_dec (count n x) (count n y)) as [eq|ne].
      + rewrite (proj1 (e x y h) eq),(proj1 (d x y h) eq). lia.
      + assert (t : successor (count n x)=count n y) by (unfold successor;lia).
        rewrite (proj2 (e x y h) t),(proj2 (d x y h) t). unfold addN,c. lia. }
  intro x. specialize (inc _ _ (bottom n x)). rewrite (proj1 a),(proj1 u) in inc. exact inc.
Qed.

Theorem restore_law : RestoreLaw.
Proof.
  intros n c [root ok].
  destruct (walk_law n c ok) as [a e].
  set (f:=walk n c).
  set (P:=fun x=>Shade n f x=c x).
  assert (start : P empty) by exact (eq_trans (proj1 (proj1 (paint_law n f a))) (eq_sym root)).
  assert (advance : forall x y,Part n x y->count n y<=count n x+1->P x->P y).
  { intros x y sub gap h. pose proof (less _ _ _ sub) as le.
    change ((count n x+f x) mod 3=c x) in h.
    change ((count n y+f y) mod 3=c y).
    destruct (Nat.eq_dec (count n x) (count n y)) as [eq|ne].
    - pose proof (proj1 (proj2 ok x y sub) eq) as p.
      assert (q : f x=f y) by exact (proj1 (e x y sub) eq).
      now rewrite <-eq,<-q,h,p.
    - assert (t : successor (count n x)=count n y) by (unfold successor;lia).
      assert (d : f y=f x+hop (c x) (c y)) by exact (proj2 (e x y sub) t).
      pose proof (stepFacts _ _ (conj (conj (proj1 ok x) (proj1 ok y))
        (proj2 (proj2 ok x y sub) t))) as z.
      unfold successor in t.
      replace (count n y+f y) with (count n x+f x+(1+hop (c x) (c y))) by lia.
      rewrite (add_mod (count n x+f x)),h,Nat.add_assoc. exact (proj2 z). }
  intro x.
  exact (propagate n (fun u v => P u->P v) (fun _ _ _ h g v => g (h v))
    advance _ _ (bottom n x) start).
Qed.

Theorem grant_law : GrantLaw.
Proof.
  intros n c p.
  destruct (proj2 (extension_law n _) (proj1 (walk_law _ _ (proj2 p)))) as [b h].
  assert (eq : forall x, b x=Other n (walk n c) x) by (intro x;exact (other_law n _ _ h x)).
  split.
  - intro x. rewrite <- eq. exact (proj1 h x).
  - intros s x y u v. rewrite <- eq. exact (proj2 h s x y u v).
Qed.

Theorem policy_law : PolicyLaw.
Proof.
  intros n a b h. pose proof (proj1 (extension_law n a) (ex_intro _ b h)) as f.
  split; [exact (proj1 (paint_law n a f))|].
  intro x. pose proof (recover_law n a f x) as p. split;[exact p|].
  unfold eqN,Other. rewrite p. symmetry. exact (other_law n a b h x).
Qed.
