From Stdlib Require Import Arith Bool Lia.
Require Import RunNames Retired Keep Roof Fingerprint Partner Dispatch Calendar.

Definition someScope (p : Scope -> Prop) := exists d,p d.

Definition Skip : nat -> Seen :=
fun a k => notB (sameN k a)
.

Definition Hole : nat -> Seen -> Prop :=
fun t w => someN (fun a => both (ltN a t) (eqB (w a) off))
.

Definition Rival : nat -> nat -> Seen -> Scope -> nat -> Seen -> nat -> Seen -> Prop :=
fun n t w d i s j r => both (ltN j n) (both (neN i j)
  (both (d j r) (Compatible n t w i s j r)))
.

Definition Trap : nat -> nat -> Scope -> nat -> Seen -> Prop :=
fun n t d i s => both (allN (fun a => implies (ltN a t) (Alternative n t (Skip a) d i s)))
  (deny (Alternative n t allOn d i s))
.

Definition Defect : nat -> nat -> bool -> Seen -> Prop :=
fun t a b r => both (eqB (r a) b) (Constant t (Skip a) r (notB b))
.

Definition Shape : nat -> nat -> Scope -> nat -> Seen -> Prop :=
fun n t d i s => both (Constant t allOn s (s zero))
  (both (deny (Opposite n t allOn d i (s zero)))
    (allN (fun a => implies (ltN a t) (someSeen (fun r =>
      both (d (Turn n (s zero) i) r) (Defect t a (s zero) r))))))
.

Definition TableOf : nat -> nat -> nat -> Scope -> nat -> Seen -> (nat -> nat) -> Points -> Prop :=
fun n t m d i s ids rs => allN (fun a => implies (ltN a t)
  (someN (fun k => both (ltN k m) (Rival n t (Skip a) d i s (ids k) (rs k)))))
.

Definition CanFool : nat -> nat -> nat -> Prop :=
fun n t m => someN (fun i => someSeen (fun s =>
  someMap (fun ids => somePoints (fun rs =>
    someScope (fun d => both (ltN i n) (both (d i s)
      (both (TableOf n t m d i s ids rs) (deny (Alternative n t allOn d i s)))))))))
.

Definition Spike : nat -> Seen :=
fun a k => sameN a k
.

Definition Shop : nat -> Scope :=
fun t j r => either
  (both (eqN j one) (someN (fun a => both (ltN a t)
    (allN (fun k => eqB (r k) (Spike a k))))))
  (both (neN j one) (allN (fun k => eqB (r k) lit)))
.

Definition EveryPair : nat -> nat -> Scope -> nat -> Seen -> Prop :=
fun n t d i s => allN (fun a => allN (fun b => implies (ltN a t)
  (implies (ltN b t) (Alternative n t (Dates a b) d i s))))
.

Definition TestLaw : Prop :=
allN (fun n => allN (fun t => allScope (fun d => allN (fun i => allSeen (fun s =>
  iffP (Trap n t d i s)
    (allSeen (fun w => iffP (Alternative n t w d i s) (Hole t w))))))))
.

Definition UnionLaw : Prop :=
allN (fun n => allN (fun t => allScope (fun d => allN (fun i => allSeen (fun s =>
  allN (fun a => allN (fun b => allN (fun j => allSeen (fun r =>
    implies (neN a b) (implies (Rival n t (Skip a) d i s j r)
      (implies (Rival n t (Skip b) d i s j r) (Rival n t allOn d i s j r))))))))))))
.

Definition PanelLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => allScope (fun d => allN (fun i => allSeen (fun s =>
  allMap (fun ids => allPoints (fun rs =>
    implies (TableOf n t m d i s ids rs)
      (implies (deny (Alternative n t allOn d i s)) (leN t m))))))))))
.

Definition PairLaw : Prop :=
allN (fun n => allN (fun t => allScope (fun d => allN (fun i => allSeen (fun s =>
  implies (leN three t) (implies (Trap n t d i s) (EveryPair n t d i s)))))))
.

Definition ConstantLaw : Prop :=
allN (fun n => allN (fun t => allScope (fun d => allN (fun i => allSeen (fun s =>
  implies (leN three n) (implies (ltN i n) (implies (EveryPair n t d i s) (Level t s))))))))
.

Definition RivalLaw : Prop :=
allN (fun n => allN (fun t => allScope (fun d => allN (fun i => allSeen (fun s =>
  allN (fun a => allN (fun j => allSeen (fun r =>
    implies (leN three n) (implies (leN three t) (implies (ltN i n)
      (implies (Trap n t d i s) (implies (ltN a t) (implies (Rival n t (Skip a) d i s j r)
        (both (eqN j (Turn n (s zero) i)) (Defect t a (s zero) r)))))))))))))))
.

Definition ShapeLaw : Prop :=
allN (fun n => allN (fun t => allScope (fun d => allN (fun i => allSeen (fun s =>
  implies (leN three n) (implies (leN three t) (implies (ltN i n)
    (iffP (Trap n t d i s) (Shape n t d i s)))))))))
.

Definition AdmitLaw : Prop :=
allN (fun t => allN (fun j => implies (ltN zero t) (someSeen (Shop t j))))
.

Definition ConstructionLaw : Prop :=
allN (fun n => allN (fun t => implies (leN three n) (implies (leN two t)
  (both (Shop t zero allOn)
    (both (Trap n t (Shop t) zero allOn)
      (TableOf n t t (Shop t) zero allOn (fun _ => one) Spike))))))
.

Definition ExactLaw : Prop :=
allN (fun n => allN (fun t => allN (fun m => implies (leN three n)
  (implies (leN two t) (iffP (CanFool n t m) (leN t m))))))
.

Definition TwoLaw : Prop :=
both (Trap three two Free zero (Spike zero))
  (deny (Shape three two Free zero (Spike zero)))
.

Definition DifferentLaw : Prop :=
allN (fun n => allN (fun t => implies (leN three n) (implies (leN two t)
  (deny (Protected n t (Dates zero one) (Shop t))))))
.

Lemma skip_on a k (ne : k<>a) : Skip a k=true.
Proof. unfold Skip,notB,sameN. now rewrite (proj2 (Nat.eqb_neq _ _) ne). Qed.

Lemma avoid t a k (h : Watched t (Skip a) k) : k<>a.
Proof.
  destruct h as [_ f]. intro q. subst k. unfold Skip,eqB,notB,sameN,lit in f.
  rewrite Nat.eqb_refl in f. discriminate.
Qed.

Lemma as_alt n t w d i s j r (x : Rival n t w d i s j r) :
    Alternative n t w d i s.
Proof.
  destruct x as [a [b c]]. exists j. split;[assumption|]. split;[assumption|].
  exists r. assumption.
Qed.

Lemma hole_or_all t w : Hole t w \/ (forall k,k<t -> w k=true).
Proof.
  induction t as [|t ih].
  - right. intros k h. lia.
  - destruct ih as [[a [ha e]]|old].
    + left. exists a. split;[unfold ltN in *;lia|exact e].
    + destruct (w t) eqn:e.
      * right. intros k h. destruct (Nat.eq_dec k t);[now subst k|apply old;lia].
      * left. exists t. exact (conj (Nat.lt_succ_diag_r _) e).
Qed.

Theorem test_law : TestLaw.
Proof.
  intros n t d i s. split.
  - intros [miss no] w. split.
    + intros [j [hj [ne [r [a c]]]]].
      destruct (hole_or_all t w) as [h|all];[exact h|].
      exfalso. apply no. exists j. split;[exact hj|]. split;[exact ne|]. exists r. split;[exact a|].
      intros k [hk _]. exact (c k (conj hk (all k hk))).
    + intros [a [ha eq]]. destruct (miss a ha) as [j [hj [ne [r [u e]]]]].
      exists j. split;[exact hj|]. split;[exact ne|]. exists r. split;[exact u|].
      intros k [hk v]. apply e. split;[assumption|]. apply skip_on.
      intro q. subst k. unfold eqB,off,lit in eq,v. congruence.
  - intro p. split.
    + intros a h. apply (proj2 (p _)). exists a. split;[exact h|].
      unfold eqB,Skip,sameN,notB,off. now rewrite Nat.eqb_refl.
    + intro a. destruct (proj1 (p _) a) as [k [_ e]]. discriminate e.
Qed.

Theorem union_law : UnionLaw.
Proof.
  intros n t d i s a b j r ne [hj [diff [ad u]]] [_ [_ [_ v]]].
  split;[exact hj|]. split;[exact diff|]. split;[exact ad|].
  intros k [hk _]. destruct (Nat.eq_dec k a).
  - subst k. exact (v a (conj hk (skip_on _ _ ne))).
  - apply u. split;[assumption|apply skip_on;assumption].
Qed.

Lemma finite_choices t (P : nat -> nat -> Prop)
  (h : forall a,a<t -> exists k,P a k) :
  exists f : nat -> nat,forall a,a<t -> P a (f a).
Proof.
  induction t as [|t ih].
  - exists (fun x => x). intros k hk. lia.
  - destruct (ih (fun a ha => h a ltac:(lia))) as [f good].
    destruct (h t (Nat.lt_succ_diag_r _)) as [v pv].
    exists (fun a => if Nat.eq_dec a t then v else f a).
    intros a ha. destruct (Nat.eq_dec a t);[now subst a|apply good;lia].
Qed.

Theorem panel_law : PanelLaw.
Proof.
  intros n t m d i s ids rs table no.
  destruct (finite_choices t (fun a k => k<m /\ Rival n t (Skip a) d i s (ids k) (rs k))
               table) as [tag p].
  apply (proj1 (capacity_law _ _)). exists tag.
  split;[intros a h;exact (proj1 (p a h))|].
  apply (proj2 (label_law _ _)). intros a b ha hb e.
  destruct (Nat.eq_dec a b) as [same|ne];[exact same|].
  pose proof (proj2 (p a ha)) as u. unfold eqN in e. rewrite e in u.
  pose proof (union_law _ _ _ _ _ _ _ _ _ ne u (proj2 (p b hb))) as full.
  exact (False_rect _ (no (as_alt _ _ _ _ _ _ _ _ full))).
Qed.

Lemma another t a b (ht : 3<=t) : exists k,k<t /\ k<>a /\ k<>b.
Proof.
  destruct (Nat.eq_dec 0 a),(Nat.eq_dec 0 b),(Nat.eq_dec 1 a),(Nat.eq_dec 1 b);
     first [exists 0;lia|exists 1;lia|exists 2;lia].
Qed.

Theorem pair_law : PairLaw.
Proof.
  intros n t d i s ht h a b _ _.
  destruct (another t a b ht) as [k [hk [x y]]].
  apply (proj2 (proj1 (test_law _ _ _ _ _) h (Dates a b))).
  exists k. split;[exact hk|]. unfold Dates,eqB,orB,off,sameN.
  now rewrite (proj2 (Nat.eqb_neq _ _) x),(proj2 (Nat.eqb_neq _ _) y).
Qed.

Theorem constant_law : ConstantLaw.
Proof.
  intros n t d i s hn hi pairs a b ha hb.
  pose proof (left_date t a b ha) as hk.
  destruct (proj1 (scope_law n t _ a d i s hn hk hi) (pairs _ _ ha hb)) as [f _].
  exact (eq_sym (f b (right_date _ _ _ hb))).
Qed.

Lemma steady n t d i s (hn : 3<=n) (ht : 3<=t) (hi : i<n) (p : Trap n t d i s) :
    Constant t allOn s (s zero).
Proof.
  intros k [hk _]. apply (constant_law n t d i s hn hi (pair_law _ _ _ _ _ ht p));
    [assumption|unfold ltN,zero;lia].
Qed.

Lemma missing_opposite n t d i s (hn : 3<=n) (ht : 3<=t) (hi : i<n) (p : Trap n t d i s) :
    ~Opposite n t allOn d i (s zero).
Proof.
  assert (w : Watched t allOn zero) by (split;[unfold ltN,zero;lia|reflexivity]).
  intro b. apply (proj2 p). apply (proj2 (scope_law _ _ _ _ _ _ _ hn w hi)).
  exact (conj (steady _ _ _ _ _ hn ht hi p) b).
Qed.

Theorem rival_law : RivalLaw.
Proof.
  intros n t d i s a j r hn ht hi p ha [hj [ne [ad c]]].
  pose proof (steady _ _ _ _ _ hn ht hi p) as flat.
  destruct (another t a a ht) as [k [hk [x _]]].
  assert (w : Watched t (Skip a) k) by exact (conj hk (skip_on a k x)).
  pose proof (proj1 (trace_law n t (Skip a) k i s j r hn w hi hj ne) c) as z.
  rewrite (flat k (conj hk eq_refl)) in z.
  destruct z as [e [_ rev]]. split;[assumption|]. split;[|assumption].
  destruct (Bool.bool_dec (r a) (s zero)) as [u|u];[exact u|].
  exfalso. apply (missing_opposite n t d i s hn ht hi p).
  unfold eqN in e. subst j. exists r. split;[exact ad|].
  intros l [hl _]. destruct (Nat.eq_dec l a).
  - subst l. unfold eqB,notB. destruct (r a),(s zero);try reflexivity;congruence.
  - apply rev. split;[assumption|apply skip_on;assumption].
Qed.

Theorem shape_law : ShapeLaw.
Proof.
  intros n t d i s hn ht hi. split.
  - intro p. split;[exact (steady _ _ _ _ _ hn ht hi p)|].
    split;[exact (missing_opposite _ _ _ _ _ hn ht hi p)|].
    intros a ha. destruct (proj1 p a ha) as [j [hj [ne [r [ad c]]]]].
    destruct (rival_law n t d i s a j r hn ht hi p ha
        (conj hj (conj ne (conj ad c)))) as [e z].
    exists r. unfold eqN in e. now subst j.
  - intros [f [blocked cases]]. split.
    + intros a ha. destruct (cases _ ha) as [r [ad [_ u]]].
      destruct (hidden_law n (s zero) i hn hi) as [hj [ne e]].
      exists (Turn n (s zero) i). split;[exact hj|]. split;[exact ne|].
      exists r. split;[exact ad|].
      intros l hl. rewrite (f l (conj (proj1 hl) eq_refl)),(u _ hl). exact e.
    + intro y. assert (w : Watched t allOn zero) by
        (split;[change (3<=t) in ht;unfold ltN,zero;lia|reflexivity]).
      exact (blocked (proj2 (proj1 (scope_law n t allOn zero d i s hn w hi) y))).
Qed.

Lemma spike_in t a (h : a<t) : Shop t one (Spike a).
Proof.
  left. split;[reflexivity|]. exists a. split;[exact h|intro;reflexivity].
Qed.

Lemma real_in t : Shop t zero allOn.
Proof.
  right. split;[unfold neN,zero,one;lia|intro;reflexivity].
Qed.

Theorem admit_law : AdmitLaw.
Proof.
  intros t j ht. destruct (Nat.eq_dec j one).
  - subst j. exists (Spike zero). apply spike_in. assumption.
  - exists allOn. right. split;[assumption|intro;reflexivity].
Qed.

Lemma first_turn n (h : 3<=n) : Turn n lit zero=one.
Proof.
  unfold Turn,lit,choose,zero,one,testLT,successor.
  destruct (Nat.ltb_spec0 1 n);[reflexivity|lia].
Qed.

Lemma example_row n t a (hn : 3<=n) (ha : a<t) :
    Rival n t (Skip a) (Shop t) zero allOn one (Spike a).
Proof.
  pose proof (hidden_law n lit zero hn ltac:(unfold ltN,zero;lia)) as v.
  rewrite (first_turn _ hn) in v.
  destruct v as [hj [ne c]].
  split;[exact hj|]. split;[exact ne|]. split;[exact (spike_in _ _ ha)|].
  intros k h. assert (e : Spike a k=notB lit).
  { unfold Spike,sameN,notB,lit. apply Nat.eqb_neq. exact (not_eq_sym (avoid _ _ _ h)). }
  rewrite e. exact c.
Qed.

Theorem construction_law : ConstructionLaw.
Proof.
  intros n t hn ht. split;[apply real_in|]. split.
  - split.
    + intros a ha. exact (as_alt _ _ _ _ _ _ _ _ (example_row n t a hn ha)).
    + intro z. change (2<=t) in ht. change (3<=n) in hn.
      assert (w : Watched t allOn zero) by
        (split;[unfold ltN,zero;lia|reflexivity]).
      pose proof (proj2 (proj1 (scope_law n t allOn zero (Shop t) zero allOn hn w
                  ltac:(unfold ltN,zero;lia)) z)) as e.
      destruct e as [r [pr rev]].
      change (Shop t (Turn n lit zero) r) in pr. rewrite (first_turn _ hn) in pr.
      destruct pr as [[_ [a [ha p]]]|[bad _]];[|exact (bad eq_refl)].
      pose proof (rev a (conj ha eq_refl)) as q. rewrite (p a) in q.
      unfold eqB,Spike,sameN in q. rewrite Nat.eqb_refl in q. discriminate.
  - intros a ha. exists a. exact (conj ha (example_row n t a hn ha)).
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros n t m hn ht. split.
  - intros [i [s [ids [rs [d [_ [_ [p z]]]]]]]].
    exact (panel_law _ _ _ _ _ _ _ _ p z).
  - intro h. exists zero,allOn,(fun _ => one),Spike,(Shop t).
    split;[unfold ltN,zero;change (3<=n) in hn;lia|].
    split;[apply real_in|]. split.
    + intros a ha. exists a. split.
      * unfold ltN in *. unfold leN in h. lia.
      * exact (example_row _ _ _ hn ha).
    + exact (proj2 (proj1 (proj2 (construction_law n t hn ht)))).
Qed.

Theorem two_law : TwoLaw.
Proof.
  split.
  - split.
    + intros k hk. apply (proj2 (reader_law three two (Skip k) zero (Spike zero)
            (Nat.le_refl _) ltac:(unfold ltN,zero,three;lia))).
      change (k<2) in hk. destruct k as [|[|k]];[reflexivity|reflexivity|lia].
    + apply (break_law three two allOn zero (Spike zero) zero one Free);
      unfold Watched,both,leN,ltN,three,zero,one,two,lit,eqB,deny;
      try (split;[lia|reflexivity]); try lia;discriminate.
  - intros [p _]. assert (a : Watched two allOn one) by (split;[unfold ltN,one,two;lia|reflexivity]).
    pose proof (p one a) as v.
    discriminate v.
Qed.

Theorem different_law : DifferentLaw.
Proof.
  intros n t hn ht ok. change (3<=n) in hn. change (2<=t) in ht.
  assert (hi : one<n) by (unfold one;lia).
  assert (ha : zero<t) by (unfold zero;lia).
  assert (hb : one<t) by (unfold one;lia).
  apply (break_law n t (Dates zero one) one (Spike zero) zero one (Shop t) hn hi
    (conj ha eq_refl) (conj hb eq_refl) ltac:(discriminate)).
  exact (ok one (Spike zero) hi (spike_in t zero ha)).
Qed.
