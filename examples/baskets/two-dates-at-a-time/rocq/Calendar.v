From Stdlib Require Import Arith Bool Lia.
Require Import RunNames Retired CompleteTable Keep Roof Fingerprint Partner Dispatch.

Definition Dates : nat -> nat -> Seen :=
fun a b k => orB (sameN k a) (sameN k b)
.

Definition Protected : nat -> nat -> Seen -> Scope -> Prop :=
fun n t w d => allN (fun i => allSeen (fun s =>
  implies (ltN i n) (implies (d i s) (Alternative n t w d i s))))
.

Definition FitsDates : nat -> nat -> (nat -> nat) -> (nat -> nat) -> Prop :=
fun t m f g => allN (fun k => implies (ltN k m)
  (both (ltN (f k) t) (ltN (g k) t)))
.

Definition Checked : nat -> nat -> nat -> (nat -> nat) -> (nat -> nat) -> Scope -> Prop :=
fun n t m f g d => allN (fun k => implies (ltN k m)
  (Protected n t (Dates (f k) (g k)) d))
.

Definition Enough : nat -> nat -> nat -> (nat -> nat) -> (nat -> nat) -> Prop :=
fun n t m f g => allScope (fun d => implies (Checked n t m f g d)
  (Protected n t allOn d))
.

Definition Quiet : nat -> (nat -> nat) -> (nat -> nat) -> Seen -> Prop :=
fun m f g q => allN (fun k => implies (ltN k m) (eqB (q (f k)) (q (g k))))
.

Definition Level : nat -> Seen -> Prop :=
fun t q => allN (fun a => allN (fun b =>
  implies (ltN a t) (implies (ltN b t) (eqB (q a) (q b)))))
.

Definition Joined : nat -> nat -> (nat -> nat) -> (nat -> nat) -> Prop :=
fun t m f g => allSeen (fun q => implies (Quiet m f g q) (Level t q))
.

Definition Across : nat -> Seen -> Prop :=
fun t q => someN (fun a => someN (fun b =>
  both (ltN a t) (both (ltN b t) (deny (eqB (q a) (q b))))))
.

Definition Glue : nat -> nat -> nat -> nat -> nat :=
fun t a b x => choose (sameN x t)
  (choose (sameN b t) (least a (subN t one)) b)
  (choose (sameN x b) (choose (sameN a t) b a) x)
.

Definition CoversDates : nat -> (nat -> nat) -> Prop :=
fun t h => both (allN (fun x => implies (ltN x (successor t)) (ltN (h x) t)))
  (allN (fun y => implies (ltN y t) (someN (fun x => both (ltN x (successor t)) (eqN (h x) y)))))
.

Definition Center : nat -> nat :=
fun _ => zero
.

Definition Spoke : nat -> nat -> nat :=
fun t k => least (successor k) (subN t one)
.

Definition Available : nat -> nat -> nat -> Prop :=
fun n t m => someMap (fun f => someMap (fun g => both (FitsDates t m f g) (Enough n t m f g)))
.

Definition RestrictLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g => allScope (fun d =>
  implies (Protected n t allOn d) (Checked n t m f g d)))))))
.

Definition LocalLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g => allScope (fun d =>
  implies (leN three n) (implies (FitsDates t m f g) (implies (Checked n t m f g d)
    (allN (fun i => allSeen (fun s => implies (ltN i n) (implies (d i s) (Quiet m f g s)))))))))))))
.

Definition PhaseTestLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g => allSeen (fun q =>
  implies (leN three n) (implies (FitsDates t m f g)
    (iffP (Checked n t m f g (Phases q)) (Quiet m f g q)))))))))
.

Definition EscalateLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g =>
  implies (leN three n) (implies (leN two t) (implies (FitsDates t m f g)
    (implies (Joined t m f g) (Enough n t m f g)))))))))
.

Definition WitnessLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g => allSeen (fun q =>
  implies (leN three n) (implies (FitsDates t m f g) (implies (Quiet m f g q) (implies (Across t q)
    (both (Checked n t m f g (Phases q)) (deny (Protected n t allOn (Phases q)))))))))))))
.

Definition NetworkLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g =>
  implies (leN three n) (implies (leN two t) (implies (FitsDates t m f g)
    (iffP (Enough n t m f g) (Joined t m f g)))))))))
.

Definition GlueLaw : Prop :=
allN (fun t => allN (fun a => allN (fun b =>
  implies (ltN zero t) (implies (ltN a (successor t)) (implies (ltN b (successor t))
    (both (eqN (Glue t a b a) (Glue t a b b)) (CoversDates t (Glue t a b))))))))
.

Definition ShortLaw : Prop :=
allN (fun t => allN (fun m => allMap (fun f => allMap (fun g =>
  implies (ltN (successor m) t) (implies (FitsDates t m f g)
    (someSeen (fun q => both (Quiet m f g q) (Across t q))))))))
.

Definition BudgetLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allMap (fun f => allMap (fun g =>
  implies (leN three n) (implies (leN two t) (implies (FitsDates t m f g)
    (implies (Enough n t m f g) (leN t (successor m))))))))))
.

Definition StarLaw : Prop :=
allN (fun t => allN (fun m => implies (leN two t) (implies (leN t (successor m))
  (both (FitsDates t m Center (Spoke t)) (Joined t m Center (Spoke t))))))
.

Definition PriceLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m =>
  implies (leN three n) (implies (leN two t)
    (iffP (Available n t m) (leN t (successor m)))))))
.

Lemma left_date t a b (h : a<t) : Watched t (Dates a b) a.
Proof.
  split;[assumption|]. unfold Dates,orB,eqB,lit,sameN. now rewrite Nat.eqb_refl.
Qed.

Lemma right_date t a b (h : b<t) : Watched t (Dates a b) b.
Proof.
  split;[assumption|]. unfold Dates,orB,eqB,lit,sameN.
  now rewrite Nat.eqb_refl,Bool.orb_true_r.
Qed.

Lemma endpoints t a b k : Watched t (Dates a b) k -> k=a \/ k=b.
Proof.
  intros [_ e]. unfold Dates,eqB,lit,sameN,orB in e.
  now rewrite Bool.orb_true_iff,!Nat.eqb_eq in e.
Qed.

Theorem restrict_law : RestrictLaw.
Proof.
  intros n t m f g d good k _ i s hi p.
  destruct (good i s hi p) as [j [hj [ne [r [v c]]]]].
  exists j. split;[assumption|]. split;[assumption|].
  exists r. split;[assumption|].
  intros l [h _]. exact (c l (conj h eq_refl)).
Qed.

Theorem local_law : LocalLaw.
Proof.
  intros n t m f g d hn fit ok i s hi p k hk.
  destruct (fit k hk) as [a b].
  pose proof (ok k hk i s hi p) as e.
  pose proof (proj1 (scope_law n t _ _ d i s hn (left_date _ _ _ a) hi) e) as z.
  exact (eq_sym (proj1 z _ (right_date _ _ _ b))).
Qed.

Lemma base q i : Phases q i q.
Proof. left. intro k. reflexivity. Qed.

Theorem phase_test_law : PhaseTestLaw.
Proof.
  intros n t m f g q hn fit. split.
  - intro ok. assert (h : 0<n) by (change (3<=n) in hn;lia).
    exact (local_law _ _ _ _ _ _ hn fit ok 0 q h (base q 0)).
  - intros e k hk i s hi p.
    apply (proj2 (mirror_law _ _ _ _ _ _ hn hi p (phase_law _ _))).
    apply (proj2 (consistent _ _ _)).
    assert (eq : s (f k)=s (g k)).
    { destruct p as [a|a].
      - rewrite (a (f k)),(a (g k)). exact (e k hk).
      - rewrite (a (f k)),(a (g k)). exact (f_equal notB (e k hk)). }
    exists (s (f k)). intros j hj. destruct (endpoints _ _ _ _ hj) as [u|u].
    + now subst j.
    + subst j. exact (eq_sym eq).
Qed.

Lemma nonempty_schedule t m f g (ht : 2<=t) (net : Joined t m f g) : 0<m.
Proof.
  destruct m;[|lia].
  assert (c : Quiet 0 f g (Retired.singleton 0)).
  { intros k h. unfold ltN in h. lia. }
  pose proof (net _ c 0 1 (ltac:(unfold ltN;lia)) (ltac:(unfold ltN;lia))) as e.
  change (true=false) in e. discriminate.
Qed.

Theorem escalate_law : EscalateLaw.
Proof.
  intros n t m f g hn ht fit net d ok i s hi p.
  pose proof (nonempty_schedule _ _ _ _ ht net) as first.
  pose proof (proj1 (fit 0 first)) as a.
  destruct (ok 0 first i s hi p) as [j [hj [ne [r [v c]]]]].
  pose proof (net _ (local_law n t m f g d hn fit ok i s hi p)) as one.
  pose proof (net _ (local_law n t m f g d hn fit ok j r hj v)) as two.
  exists j. split;[assumption|]. split;[assumption|].
  exists r. split;[assumption|]. intros l [hl _].
  rewrite (one l _ hl a),(two l _ hl a).
  exact (c _ (left_date _ _ _ a)).
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  intros n t m f g q hn fit quiet [a [b [ha [hb neq]]]].
  split;[exact (proj2 (phase_test_law _ _ _ _ _ _ hn fit) quiet)|].
  intro y. assert (hi : 0<n) by (change (3<=n) in hn;lia).
  exact (break_law n t allOn 0 q a b (Phases q) hn hi (conj ha eq_refl)
    (conj hb eq_refl) neq (y 0 q hi (base q 0))).
Qed.

Theorem network_law : NetworkLaw.
Proof.
  intros n t m f g hn ht fit. split.
  - intros enough q quiet a b ha hb.
    destruct (Bool.bool_dec (q a) (q b)) as [x|x];[exact x|].
    assert (cut : Across t q) by (exists a,b;exact (conj ha (conj hb x))).
    destruct (witness_law _ _ _ _ _ _ hn fit quiet cut) as [ok fail].
    exact (False_rect _ (fail (enough (Phases q) ok))).
  - apply (escalate_law n t m f g hn ht fit).
Qed.

Theorem glue_law : GlueLaw.
Proof.
  intros t a b h ha hb. change (0<t) in h.
  change (a<S t) in ha. change (b<S t) in hb.
  unfold both,CoversDates,allN,implies,someN,both,eqN,ltN,successor.
  split.
  - unfold Glue,choose,sameN,subN,least,one.
    destruct (Nat.eqb_spec a t),(Nat.eqb_spec b t),
      (Nat.eqb_spec a b),(Nat.eqb_spec b b);lia.
  - split.
    + intros x hx. unfold Glue,choose,sameN,subN,least,one.
      destruct (Nat.eqb_spec x t),(Nat.eqb_spec b t),
        (Nat.eqb_spec x b),(Nat.eqb_spec a t);lia.
    + intros y hy. destruct (Nat.eq_dec y b) as [e|e].
      * subst y. exists t. split;[lia|]. unfold Glue,choose,sameN.
        destruct (Nat.eqb_spec t t),(Nat.eqb_spec b t);lia.
      * exists y. split;[lia|]. unfold Glue,choose,sameN.
        destruct (Nat.eqb_spec y t),(Nat.eqb_spec y b);lia.
Qed.

Theorem short_law : ShortLaw.
Proof.
  intros t m. revert t. induction m as [|m ih];intros t f g h fit.
  - change (1<t) in h. exists (Retired.singleton 0). split.
    + intros k v. unfold ltN in v. lia.
    + exists 0,1. split;[unfold ltN;lia|]. split;[exact h|].
      change (true<>false). discriminate.
  - destruct t as [|t];[unfold ltN in h;lia|]. change (S (S m)< S t) in h.
    destruct (fit m (Nat.lt_succ_diag_r m)) as [ha hb].
    pose proof (glue_law t _ _ ltac:(unfold ltN,zero;lia) ha hb) as key.
    set (v:=Glue t (f m) (g m)) in *.
    destruct key as [tied [into onto]].
    assert (e : FitsDates t m (fun k => v (f k)) (fun k => v (g k))).
    { intros k hk. unfold ltN in hk.
      destruct (fit k ltac:(unfold ltN;lia)) as [a b]. split;apply into;assumption. }
    destruct (ih t _ _ ltac:(unfold ltN,successor;lia) e)
        as [q [c [a [b [pa [pb neq]]]]]].
    destruct (onto _ pa) as [x [hx ex]]. destruct (onto _ pb) as [y [hy ey]].
    exists (fun z => q (v z)). split.
    + intros k hk. change (k<S m) in hk.
      destruct (Nat.eq_dec k m).
      * subst k. exact (f_equal q tied).
      * apply c. unfold ltN. lia.
    + exists x,y. split;[assumption|]. split;[assumption|].
      rewrite ex,ey. exact neq.
Qed.

Theorem budget_law : BudgetLaw.
Proof.
  intros n t m f g hn ht fit ok.
  destruct (le_lt_dec t (S m)) as [e|e];[exact e|].
  destruct (short_law t m f g e fit) as [q [quiet cut]].
  destruct (witness_law n t m f g q hn fit quiet cut) as [a fail].
  exact (False_rect _ (fail (ok _ a))).
Qed.

Theorem star_law : StarLaw.
Proof.
  intros t m ht h. change (2<=t) in ht. change (t<=S m) in h. split.
  - intros k _. unfold both,ltN,Spoke,Center,zero,least,successor,subN,one. lia.
  - intros q quiet.
    assert (z : forall k,k<t -> q 0=q k).
    { intros [|k] hk;[reflexivity|].
      pose proof (quiet k ltac:(unfold ltN;lia)) as e.
      unfold eqB,Spoke,Center,zero,least,successor,subN,one in e.
      rewrite Nat.min_l in e by lia. exact e. }
    intros a b ha hb. exact (eq_trans (eq_sym (z a ha)) (z b hb)).
Qed.

Theorem price_law : PriceLaw.
Proof.
  intros n t m hn ht. split.
  - intros [f [g [v ok]]]. exact (budget_law _ _ _ _ _ hn ht v ok).
  - intro h. destruct (star_law _ _ ht h) as [fit net].
    exists Center,(Spoke t). split;[exact fit|].
    exact (escalate_law _ _ _ _ _ hn ht fit net).
Qed.
