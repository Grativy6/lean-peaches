(* Three Reviewers. The vocabulary of common/Triangle.terms. *)
Definition Rel (D : Type) := D -> D -> Prop.
Definition Bit := bool.
Definition oneBit : Bit := true.
Definition addBit (x y : Bit) := xorb x y.
Definition flipBit (x : Bit) := negb x.
Definition stay (x : Bit) := x.
Definition everyType (f : Type -> Prop) : Prop := forall D, f D.
Definition everyRel (D : Type) (f : Rel D -> Prop) : Prop := forall p, f p.
Definition everyMap (D : Type) (f : (D -> D) -> Prop) : Prop := forall g, f g.
Definition everyD (D : Type) (f : D -> Prop) : Prop := forall x, f x.
Definition someD (D : Type) (f : D -> Prop) : Prop := exists x, f x.
Definition eqD (D : Type) (x y : D) : Prop := x = y.
Definition both (p q : Prop) := p /\ q.
Definition iffP (p q : Prop) := p <-> q.
Definition implies (p q : Prop) := p -> q.
Definition denied (p : Prop) := ~p.

Definition MatchAt : forall D : Type, Rel D -> Rel D -> Prop :=
fun D p q =>
  everyD D (fun b => iffP (someD D (fun a => p a b)) (someD D (fun c => q b c)))
.

Definition Local : forall D : Type, Rel D -> Rel D -> Rel D -> Prop :=
fun D p q r =>
  both (someD D (fun a => someD D (fun b => p a b)))
    (both (MatchAt D p q) (both (MatchAt D q r) (MatchAt D r p)))
.

Definition Fits : forall D : Type, Rel D -> Rel D -> Rel D -> Prop :=
fun D p q r =>
  someD D (fun a => someD D (fun b => someD D (fun c =>
    both (p a b) (both (q b c) (r c a)))))
.

Definition Path : forall D : Type, Rel D -> Rel D -> Rel D :=
fun D p q a c =>
  someD D (fun b => both (p a b) (q b c))
.

Definition ClosureLaw : Prop :=
everyType (fun D => everyRel D (fun p => everyRel D (fun q => everyRel D (fun r =>
  iffP (Fits D p q r)
    (someD D (fun a => someD D (fun c => both (Path D p q a c) (r c a))))))))
.

Definition Carries : forall D : Type, Rel D -> Rel D -> Rel D -> Prop :=
fun D p q r =>
  everyD D (fun a => everyD D (fun b => implies (p a b)
    (someD D (fun c => both (p a b) (both (q b c) (r c a))))))
.

Definition CoveredByPath : forall D : Type, Rel D -> Rel D -> Rel D -> Prop :=
fun D p q r =>
  everyD D (fun a => everyD D (fun b => implies (p a b) (Path D q r b a)))
.

Definition LosslessLaw : Prop :=
everyType (fun D => everyRel D (fun p => everyRel D (fun q => everyRel D (fun r =>
  iffP (both (Carries D p q r) (both (Carries D q r p) (Carries D r p q)))
       (both (CoveredByPath D p q r)
             (both (CoveredByPath D q r p) (CoveredByPath D r p q)))))))
.

Definition Exact : forall D : Type, D -> D -> Rel D :=
fun D i j x y => both (eqD D i x) (eqD D j y)
.

Definition ExactLaw : Prop :=
everyType (fun D => everyD D (fun a => everyD D (fun b =>
  everyD D (fun u => everyD D (fun c => everyD D (fun v => everyD D (fun w =>
    iffP (Local D (Exact D a b) (Exact D u c) (Exact D v w))
         (Fits D (Exact D a b) (Exact D u c) (Exact D v w)))))))))
.

Definition Graph : forall D : Type, (D -> D) -> Rel D :=
fun D f x y => eqD D (f x) y
.

Definition FixedLaw : Prop :=
everyType (fun D => everyMap D (fun f => everyMap D (fun g => everyMap D (fun h =>
  iffP (Fits D (Graph D f) (Graph D g) (Graph D h))
       (someD D (fun a => eqD D (h (g (f a))) a))))))
.

Definition Rule : Rel Bit -> Bit -> Prop :=
fun p s => everyD Bit (fun i => everyD Bit (fun j =>
  iffP (p i j) (eqD Bit (addBit i s) j)))
.

Definition Odd : Rel Bit -> Rel Bit -> Rel Bit -> Prop :=
fun p q r =>
  someD Bit (fun u => someD Bit (fun v => someD Bit (fun w =>
    both (Rule p u) (both (Rule q v)
      (both (Rule r w) (eqD Bit (addBit (addBit u v) w) oneBit))))))
.

Definition ObstructionLaw : Prop :=
everyRel Bit (fun p => everyRel Bit (fun q => everyRel Bit (fun r =>
  iffP (both (Local Bit p q r) (denied (Fits Bit p q r))) (Odd p q r))))
.

Definition WitnessLaw : Prop :=
both (Local Bit (Graph Bit stay) (Graph Bit stay) (Graph Bit flipBit))
     (denied (Fits Bit (Graph Bit stay) (Graph Bit stay) (Graph Bit flipBit)))
.

Theorem closure_law : ClosureLaw.
Proof.
  intros D p q r. split.
  - intros [a [b [c [ab [bc ca]]]]]. exists a,c. split.
    + exists b. now split.
    + exact ca.
  - intros [a [c [[b [ab bc]] ca]]]. exists a,b,c. repeat split; assumption.
Qed.

Lemma one_side D p q r : Carries D p q r <-> CoveredByPath D p q r.
Proof.
  split; intros H a b ab.
  - destruct (H a b ab) as [c [_ bc_ca]]. now exists c.
  - destruct (H a b ab) as [c bc_ca]. exists c. now split.
Qed.

Theorem lossless_law : LosslessLaw.
Proof.
  intros D p q r. unfold iffP, both.
  split; intros [x [y z]]; split.
  - apply (proj1 (one_side D p q r)), x.
  - split. apply (proj1 (one_side D q r p)), y. apply (proj1 (one_side D r p q)), z.
  - apply (proj2 (one_side D p q r)), x.
  - split. apply (proj2 (one_side D q r p)), y. apply (proj2 (one_side D r p q)), z.
Qed.

Lemma match_exact D (a b u c : D) :
  MatchAt D (Exact D a b) (Exact D u c) <-> b = u.
Proof.
  split.
  - intros H. assert (E : exists i, Exact D a b i b).
    { exists a. split; reflexivity. }
    destruct (proj1 (H b) E) as [j [U _]]. symmetry. exact U.
  - intros -> x. split.
    + intros [i [_ k]]. exists c. split. exact k. reflexivity.
    + intros [i [k _]]. exists a. split. reflexivity. exact k.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros D a b u c v w. unfold Local, iffP, both.
  pose proof (match_exact D a b u c) as K.
  pose proof (match_exact D u c v w) as M.
  pose proof (match_exact D v w a b) as N.
  split.
  - intros [_ [E [F G]]]. apply (proj1 K) in E. apply (proj1 M) in F. apply (proj1 N) in G. subst u v w. exists a,b,c. repeat split; reflexivity.
  - intros [x [y [z [[ax byy] [[uy cz] [vz wx]]]]]].
    unfold eqD in *. subst a b u c v w. split.
    + exists x,y. split; reflexivity.
    + split. apply (proj2 K). reflexivity. split. apply (proj2 M). reflexivity. apply (proj2 N). reflexivity.
Qed.

Theorem fixed_law : FixedLaw.
Proof.
  intros D f g h. split.
  - intros [a [b [c [ab [bc ca]]]]]. unfold Graph, eqD in *. subst b c. now exists a.
  - intros [a hgf]. exists a, (f a), (g (f a)). repeat split; try reflexivity. exact hgf.
Qed.

(* A second route to the obstruction. An incoming edge and one predecessor
   exclude at least one outgoing value. Over two values this gives uniqueness. *)
Lemma functional (p q r : Rel Bit) :
  MatchAt Bit r p -> MatchAt Bit q r -> ~ Fits Bit p q r ->
  forall a b d, p a b -> p a d -> b = d.
Proof.
  intros rp qr empty a b d ab ad.
  assert (e : exists y, p a y) by now exists b.
  destruct (proj2 (rp a) e) as [c ca].
  assert (k : exists x, r c x) by now exists a.
  destruct (proj2 (qr c) k) as [j jc].
  assert (nb : b <> j).
  { intros ->. apply empty. exists a,j,c. repeat split; assumption. }
  assert (nd : d <> j).
  { intros ->. apply empty. exists a,j,c. repeat split; assumption. }
  destruct b,d,j; congruence.
Qed.

Lemma other (x y : Bit) : x <> y -> x = flipBit y.
Proof. destruct x,y; congruence || reflexivity. Qed.

(* A nonempty report must supply both inputs and both outputs.
   The missing input is forced by going around the corner once. *)
Lemma complement_row (p q r : Rel Bit) :
  Local Bit p q r -> ~ Fits Bit p q r ->
  forall a b, p a b -> p (flipBit a) (flipBit b).
Proof.
  intros [_ [pq [qr rp]]] empty a b ab.
  assert (eb : exists x, p x b) by now exists a.
  destruct (proj1 (pq b) eb) as [c bc].
  assert (ec : exists y, q y c) by now exists b.
  destruct (proj1 (qr c) ec) as [x cx].
  assert (ea : exists z, r z x) by now exists c.
  destruct (proj1 (rp x) ea) as [y xy].
  assert (X : x <> a).
  { intros ->. apply empty. exists a,b,c. repeat split; assumption. }
  assert (Y : y <> b).
  { intros ->. apply empty. exists x,b,c. repeat split; assumption. }
  now rewrite <- (other x a X), <- (other y b Y).
Qed.

Lemma report_is_rule (p q r : Rel Bit) :
  Local Bit p q r -> ~ Fits Bit p q r -> exists s, Rule p s.
Proof.
  intros local empty.
  pose proof (complement_row p q r local empty) as complete.
  destruct local as [[a [b ab]] [_ [qr rp]]].
  pose proof (functional p q r rp qr empty) as unique.
  pose proof (complete a b ab) as opposite.
  exists (addBit a b).
  assert (total : forall i, p i (addBit i (addBit a b))).
  { intros i. destruct i,a,b; first [exact ab | exact opposite]. }
  intros i j. unfold iffP, eqD. split.
  - intros ij. apply (unique i _ _ (total i) ij).
  - intros <-. apply total.
Qed.

Lemma shift (p q r : Rel Bit) :
  Local Bit p q r -> ~ Fits Bit p q r ->
  Local Bit q r p /\ ~ Fits Bit q r p.
Proof.
  intros [[a [b ab]] [pq [qr rp]]] empty. split.
  - split.
    + assert (eb : exists x, p x b) by now exists a.
      exists b. exact (proj1 (pq b) eb).
    + split. exact qr. now split.
  - intros [y [z [x [yz [zx xy]]]]]. apply empty. exists x,y,z. repeat split; assumption.
Qed.

Lemma forced_odd (p q r : Rel Bit) : Local Bit p q r -> ~ Fits Bit p q r -> Odd p q r.
Proof.
  intros L E.
  destruct (shift p q r L E) as [L' E'].
  destruct (shift q r p L' E') as [L'' E''].
  destruct (report_is_rule p q r L E) as [u U].
  destruct (report_is_rule q r p L' E') as [v V].
  destruct (report_is_rule r p q L'' E'') as [w W].
  exists u,v,w. split. exact U. split. exact V. split. exact W.
  destruct (addBit (addBit u v) w) eqn:parity. reflexivity.
  exfalso. apply E. exists false,u,(addBit u v). split.
  - apply (proj2 (U false u)). reflexivity.
  - split.
    + apply (proj2 (V u _)). reflexivity.
    + apply (proj2 (W _ _)). exact parity.
Qed.

Lemma rule_match (p q : Rel Bit) u v : Rule p u -> Rule q v -> MatchAt Bit p q.
Proof.
  intros U V b. split; intros _.
  - exists (addBit b v). apply (proj2 (V b _)). reflexivity.
  - exists (addBit b u). apply (proj2 (U _ b)). destruct b,u; reflexivity.
Qed.

Lemma odd_fails (p q r : Rel Bit) : Odd p q r -> Local Bit p q r /\ ~ Fits Bit p q r.
Proof.
  intros [u [v [w [U [V [W par]]]]]]. split.
  - split.
    + exists false,u. apply (proj2 (U false u)). reflexivity.
    + split. exact (rule_match p q u v U V). split.
      * exact (rule_match q r v w V W).
      * exact (rule_match r p w u W U).
  - intros [a [b [c [ab [bc ca]]]]].
    apply (proj1 (U a b)) in ab. apply (proj1 (V b c)) in bc. apply (proj1 (W c a)) in ca.
    unfold eqD in *. subst b c. destruct a,u,v,w; discriminate.
Qed.

Theorem obstruction_law : ObstructionLaw.
Proof.
  intros p q r. split.
  - intros [L E]. exact (forced_odd p q r L E).
  - apply odd_fails.
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  apply odd_fails. exists false,false,true.
  split. { intros i j. destruct i; split; exact (fun h => h). }
  split. { intros i j. destruct i; split; exact (fun h => h). }
  split. { intros i j. destruct i; split; exact (fun h => h). }
  reflexivity.
Qed.
