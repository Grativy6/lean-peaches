From Stdlib Require Import Arith Bool Lia.
Require Import RunNames LineItems Shortest Withheld Redactions.

Definition Hidden : nat -> nat -> nat -> Prop :=
fun t h x => both (leN t x) (ltN x (addN t h))
.

Definition Tied : nat -> nat -> nat -> Menu -> Prop :=
fun t h m d => allN (fun x => allN (fun i => allN (fun j =>
  implies (Hidden t h x) (implies (ltN i m) (implies (ltN j m)
    (eqB (d i x) (d j x)))))))
.

Definition Silent : nat -> nat -> nat -> Menu -> Prop :=
fun t h m d => allN (fun x => allN (fun i => implies (Hidden t h x)
  (implies (ltN i m) (eqB (d i x) off))))
.

Definition Strike : nat -> nat -> nat -> Menu -> Prop :=
fun t h m d => someN (fun x => both (Hidden t h x)
  (allN (fun i => implies (ltN i m) (Miss d i x))))
.

Definition Override : nat -> Menu -> bool -> Menu :=
fun t d b i x => selectBit (before x t) (d i x) b
.

Definition SharedMatch : nat -> nat -> nat -> Menu -> Prop :=
fun t h m d => someMenu (fun e => both (Agrees t m d e)
  (both (Tied t h m e) (Whole (addN t h) m e)))
.

Definition Shared : nat -> nat -> nat -> Menu -> nat -> Prop :=
fun t h m d k => someMenu (fun e => both (Agrees t m d e)
  (both (Tied t h m e) (Cost (addN t h) m e k)))
.

Definition SameResults : nat -> nat -> nat -> Menu -> Prop :=
fun t h m d => both (iffP (SharedMatch t h m d) (CouldMatch t h m d))
  (allN (fun k => iffP (Shared t h m d k) (Attains t h m d k)))
.

Definition EqualCase : nat -> nat -> nat -> Prop :=
fun u z h => either (leN (Ceiling u h z) one) (both (eqN z zero) (eqN u two))
.

Definition Comparison : nat -> nat -> Menu -> nat -> nat -> Prop :=
fun t m d u z => both (Report t m d u z) (allN (fun h => implies (ltN zero h)
  (both (iffP (SharedMatch t h m d) (ltN zero z))
    (both (allN (fun k => iffP (Shared t h m d k)
      (either (eqN k one) (both (eqN z zero) (eqN k u)))))
      (iffP (SameResults t h m d) (EqualCase u z h))))))
.

Definition SameBack : nat -> nat -> nat -> Menu -> Menu -> Prop :=
fun t h m d e => allN (fun x => allN (fun i =>
  implies (Hidden t h x) (implies (ltN i m) (eqB (d i x) (e i x)))))
.

Definition Covered : nat -> nat -> nat -> Menu -> Prop :=
fun t h m d => allMenu (fun e => implies (SameBack t h m d e)
  (allN (fun k => implies (Cost (addN t h) m e k) (Shared t h m e k))))
.

Definition Challenge : nat -> nat -> Menu -> Menu :=
fun t a d i x => selectBit (before x t) (notB (d i a)) (d i x)
.

Definition Mixed : Menu :=
fun i x => orB (sameN x one) (sameN i zero)
.

Definition QuietLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allMenu (fun e => allN (fun k =>
  implies (Agrees t m d e) (implies (Silent t h m e)
    (iffP (Cost (addN t h) m e k) (Cost t m d k)))))))))
.

Definition HitLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d =>
  implies (ltN zero m) (implies (Strike t h m d) (Cost (addN t h) m d one))))))
.

Definition CasesLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d =>
  implies (Tied t h m d) (either (Silent t h m d) (Strike t h m d))))))
.

Definition MatchLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d =>
  iffP (SharedMatch t h m d) (CouldMatch t h m d)))))
.

Definition SpectrumLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d => allN (fun k =>
  implies (ltN zero h) (implies (ltN zero m)
    (iffP (Shared t h m d k) (either (eqN k one) (Cost t m d k)))))))))
.

Definition PauseLaw : Prop :=
allN (fun t => allN (fun h => allN (fun j => allN (fun m => allMenu (fun d => allN (fun k =>
  implies (ltN zero m) (implies (ltN zero h) (implies (ltN zero j)
    (iffP (Shared t h m d k) (Shared t j m d k))))))))))
.

Definition CompareLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d => allN (fun u => allN (fun z =>
  implies (ltN zero m) (implies (Report t m d u z) (Comparison t m d u z)))))))
.

Definition BreakLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d =>
  implies (ltN zero m) (implies (ltN zero t)
    (implies (deny (Silent t h m d)) (implies (deny (Strike t h m d))
      (someN (fun a => both (Hidden t h a)
        (both (SameBack t h m d (Challenge t a d))
          (both (Whole t m (Challenge t a d)) (Cost (addN t h) m (Challenge t a d) two))))))))))))
.

Definition BoundaryLaw : Prop :=
allN (fun t => allN (fun h => allN (fun m => allMenu (fun d =>
  implies (ltN zero m) (implies (ltN zero t) (implies (ltN zero h)
    (iffP (Covered t h m d) (either (Silent t h m d) (Strike t h m d)))))))))
.

Definition MixedLaw : Prop :=
both (Covered one two two Mixed) (deny (Tied one two two Mixed))
.

Definition EmptyLaw : Prop :=
allN (fun t => allN (fun h => allMenu (fun d =>
  both (deny (SharedMatch t h zero d)) (allN (fun k => iffP (Shared t h zero d k) (eqN k zero))))))
.

Definition NoHiddenLaw : Prop :=
allN (fun t => allN (fun m => allMenu (fun d =>
  SameResults t zero m d)))
.

Lemma expand t h m d e k w (same : Agrees t m d e)
    (ex : Exposes t m k d w) : Exposes (t+h) m k e w.
Proof.
  intros i hi. destruct (ex i hi) as [a [ha [v b]]].
  exists a. split;[exact ha|]. split;[unfold ltN in *;lia|].
  exact (eq_trans (eq_sym (same _ _ hi v)) b).
Qed.

Lemma narrow t h m d e k w (same : Agrees t m d e) (no : Silent t h m e)
    (ex : Exposes (t+h) m k e w) : Exposes t m k d w.
Proof.
  intros i hi. destruct (ex i hi) as [a [ha [v b]]].
  destruct (lt_dec (w a) t) as [l|l].
  - exists a. exact (conj ha (conj l (eq_trans (same _ _ hi l) b))).
  - assert (x : Hidden t h (w a)) by (split;[unfold leN;lia|exact v]).
    pose proof (no _ _ x hi) as z. unfold eqB,off in z. unfold Miss,eqB,lit in b. congruence.
Qed.

Theorem quiet_law : QuietLaw.
Proof.
  intros t h m d e k same no. split.
  - intros [w [c lim]]. exists w. split;[exact (narrow _ _ _ _ _ _ _ same no c)|].
    intros q v f. exact (lim q v (expand t h m d e q v same f)).
  - intros [w [c lim]]. exists w. split;[exact (expand t h m d e _ _ same c)|].
    intros q v f. exact (lim q v (narrow _ _ _ _ _ _ _ same no f)).
Qed.

Theorem hit_law : HitLaw.
Proof.
  intros t h m d hm [a [[_ ha] strike]].
  exists (fun _=>a). split.
  - intros i hi. exists 0. split;[unfold ltN,one;lia|]. exact (conj ha (strike _ hi)).
  - intros k w e. destruct (e _ hm) as [b [hb _]]. unfold ltN in hb. unfold leN,one. lia.
Qed.

Lemma scan_flags t h m (d : Menu) (b : bool) :
    (forall x i,Hidden t h x -> i<m -> d i x<>b) \/
    exists x,Hidden t h x /\ exists i,i<m /\ d i x=b.
Proof.
  assert (test : forall x, (forall i,t<=x -> i<m -> d i x<>b) \/
                   (t<=x /\ exists i,i<m /\ d i x=b)).
  { intro x. destruct (le_lt_dec t x) as [l|l].
    - destruct (finite_search m (fun i => d i x=b) (fun i => Bool.bool_dec _ _))
        as [[i [hi e]]|none].
      + right. split;[assumption|]. exists i. auto.
      + left. intros i _ hi. exact (none _ hi).
    - left. intros i a. lia. }
  destruct (table_cases (t+h) _ _ test) as [f|[a [ha [l e]]]].
  - left. intros x i [p q] hi. exact (f x q i p hi).
  - right. exists a. exact (conj (conj l ha) e).
Qed.

Lemma silent_or t h m d :
    Silent t h m d \/ exists x,Hidden t h x /\ exists i,i<m /\ d i x=true.
Proof.
  destruct (scan_flags t h m d true) as [z|u];[|now right].
  left. intros x i hx hi. specialize (z x i hx hi).
  unfold eqB,off. destruct (d i x);[contradiction|reflexivity].
Qed.

Theorem cases_law : CasesLaw.
Proof.
  intros t h m d all.
  destruct (silent_or t h m d) as [z|[x [hx [i [hi e]]]]];[left;assumption|].
  right. exists x. split;[assumption|]. intros j hj. exact (eq_trans (eq_sym (all _ _ _ hx hi hj)) e).
Qed.

Lemma initial t m d b : Agrees t m d (Override t d b).
Proof.
  intros i x _ hx. unfold Override,selectBit,before.
  now rewrite (proj2 (Nat.ltb_lt _ _) hx).
Qed.

Lemma final t d b i x (l : t<=x) : Override t d b i x=b.
Proof. unfold Override,selectBit,before. now rewrite (proj2 (Nat.ltb_ge _ _) l). Qed.

Lemma copies t h m d b : Tied t h m (Override t d b).
Proof.
  intros x i j [l _] _ _. unfold eqB.
  rewrite final,final by exact l. reflexivity.
Qed.

Theorem match_law : MatchLaw.
Proof.
  intros t h m d. split.
  - intros [e [s [_ c]]]. exists e. exact (conj s c).
  - intro hit. destruct (proj1 (Redactions.match_law _ _ _ _) hit) as [i [hi v]].
    exists (Override t d off). split;[apply initial|]. split;[apply copies|].
    exists i. split;[exact hi|]. intros x _.
    destruct (le_lt_dec t x) as [lt|lt].
    + exact (final _ _ _ _ _ lt).
    + exact (eq_trans (eq_sym (initial t m d off i x hi lt)) (v x lt)).
Qed.

Lemma same_cost t m d k j (x : Cost t m d k) (y : Cost t m d j) : k=j.
Proof. destruct x as [w a]. destruct y as [v b]. exact (unique_law _ _ _ _ _ _ _ a b). Qed.

Theorem spectrum_law : SpectrumLaw.
Proof.
  intros t h m d k hh hm. split.
  - intros [e [a [tie c]]]. destruct (cases_law t h m e tie) as [z|b].
    + right. exact (proj1 (quiet_law _ _ _ _ _ _ a z) c).
    + left. exact (same_cost _ _ _ _ _ c (hit_law _ _ _ _ hm b)).
  - intros [e|c].
    + unfold eqN in e. subst k. exists (Override t d lit). split;[apply initial|].
      split;[apply copies|]. apply (hit_law _ _ _ _ hm).
      exists t. split.
      * unfold Hidden,both,leN,ltN,addN. change (0<h) in hh. lia.
      * intros i _. exact (final _ _ _ _ _ (Nat.le_refl _)).
    + exists (Override t d off). split;[apply initial|]. split;[apply copies|].
      assert (z : Silent t h m (Override t d off)) by (intros x i [l _] _;exact (final _ _ _ _ _ l)).
      exact (proj2 (quiet_law t h m d _ k (initial _ _ _ _) z) c).
Qed.

Theorem pause_law : PauseLaw.
Proof.
  intros t h j m d k hm hh hj.
  exact (iff_trans (spectrum_law t h m d k hh hm) (iff_sym (spectrum_law t j m d k hj hm))).
Qed.

Lemma public_cost t m d u z (hm : 0<m) (report : Report t m d u z) :
    (Whole t m d <-> 0<z) /\ forall k,Cost t m d k <-> z=0 /\ k=u.
Proof.
  pose proof (report 1 ltac:(unfold ltN,zero;lia)) as p.
  assert (a : Whole t m d <-> 0<z) by
    exact (iff_trans (iff_sym (Redactions.match_law t 1 m d)) (proj1 p)).
  split;[assumption|].
  assert (at_zero : z=0 -> exists y, Cost t m d y /\ y=u).
  { intro e.
    assert (no : ~Whole t m d) by (intro w;pose proof (proj1 a w);lia).
    destruct (proj1 (find_law _ _ _) no) as [y c].
    pose proof (price_pos _ _ _ _ hm c) as y0.
    assert (b : Shared t 1 m d y).
    { apply (proj2 (spectrum_law t 1 m d y ltac:(unfold ltN,zero;lia) hm)). now right. }
    destruct b as [j [same [_ v]]].
    assert (possible : Attains t 1 m d y) by (exists j;exact (conj same v)).
    pose proof (proj2 (proj1 (proj2 p y) possible)) as le.
    unfold leN,Ceiling,addN,least in le.
    assert (q : Attains t 1 m d u).
    { apply (proj2 (proj2 p u)). unfold both,ltN,zero,leN,Ceiling,addN,least. lia. }
    destruct q as [l [g [_ [_ lim]]]]. exists y. split;[exact c|].
    destruct c as [w [x _]]. pose proof (lim y w (expand t 1 m d l y w g x)) as bound.
    unfold leN in bound. lia. }
  intro k. split.
  - intro c. pose proof (no_quote _ _ _ _ c) as no.
    assert (e : z=0).
    { destruct (Nat.eq_dec z 0);[exact e|]. exfalso. apply no. apply a. lia. }
    destruct (at_zero e) as [y [v p1]]. exact (conj e (eq_trans (same_cost _ _ _ _ _ c v) p1)).
  - intros [e f]. destruct (at_zero e) as [y [v p1]]. rewrite f,<-p1. assumption.
Qed.

Theorem compare_law : CompareLaw.
Proof.
  intros t m d u z hm r. split;[exact r|]. intros h hh.
  destruct (r _ hh) as [existsM costs].
  pose proof (match_law t h m d) as same.
  assert (prices : forall k,Shared t h m d k <-> k=1 \/ (z=0 /\ k=u)).
  { intro k. apply (iff_trans (spectrum_law _ _ _ _ _ hh hm)).
    unfold either,eqN,one. now rewrite (proj2 (public_cost t m d u z hm r) k). }
  split;[exact (iff_trans same existsM)|].
  split;[exact prices|]. split.
  - intros [_ all]. destruct (le_lt_dec (Ceiling u h z) 1) as [x|x];[left;exact x|].
    assert (two : Attains t h m d 2).
    { apply (proj2 (costs 2)). unfold both,ltN,zero,leN. lia. }
    destruct (proj1 (prices 2) (proj2 (all 2) two)) as [bad|[a b]];[lia|].
    right. exact (conj a (eq_sym b)).
  - intro e. split;[exact same|]. intro k. split.
    + intros [x [v [_ c]]]. exists x. exact (conj v c).
    + intro b. destruct (proj1 (costs k) b) as [lo hi].
      apply prices. unfold EqualCase,either,leN,both,eqN,zero,one,two,Ceiling,addN,least in e.
      unfold ltN,zero in lo. unfold leN,Ceiling,addN,least in hi. lia.
Qed.

Lemma witness_or t h m (d : Menu) :
    Strike t h m d \/ (forall x,Hidden t h x -> exists j,j<m /\ d j x=false).
Proof.
  assert (z : forall x, (t<=x -> exists j,j<m /\ d j x=false) \/
              (t<=x /\ forall j,j<m -> d j x=true)).
  { intro x. destruct (le_lt_dec t x) as [p|p].
    - destruct (finite_search m (fun j => d j x=false) (fun j => Bool.bool_dec _ _)) as
        [[j [a b]]|all].
      + left. intro. exists j. auto.
      + right. split;[assumption|]. intros j hj. specialize (all _ hj).
        destruct (d j x);[reflexivity|contradiction].
    - left. intro;lia. }
  destruct (table_cases (t+h) _ _ z) as [ok|[x [u [v f]]]].
  - right. intros x [l h0]. exact (ok x h0 l).
  - left. exists x. exact (conj (conj v u) f).
Qed.

Lemma front_edge t a d i x (hx : x<t) : Challenge t a d i x=negb (d i a).
Proof. unfold Challenge,selectBit,before,notB. now rewrite (proj2 (Nat.ltb_lt _ _) hx). Qed.

Lemma last t a d i x (hx : t<=x) : Challenge t a d i x=d i x.
Proof. unfold Challenge,selectBit,before. now rewrite (proj2 (Nat.ltb_ge _ _) hx). Qed.

Theorem break_law : BreakLaw.
Proof.
  intros t h m d hm ht some no.
  destruct (silent_or t h m d) as [s|[a [ha [i [hi e]]]]];[contradiction|].
  destruct (witness_or t h m d) as [v|each];[contradiction|].
  exists a. split;[exact ha|]. split.
  - intros x j [hx _] hj. exact (eq_sym (last _ _ _ _ _ hx)).
  - split.
    + exists i. split;[exact hi|]. intros x hx. unfold eqB,off. now rewrite front_edge,e by assumption.
    + exists (fun k=>if Nat.eqb k 0 then 0 else a).
      apply (proj2 (positive_law _ _ 1 _ _)). split.
      * intros j hj. destruct (d j a) eqn:u.
        -- exists 1. split;[change (1<2);lia|]. split;[exact (proj2 ha)|].
           exact (eq_trans (last t a d j a (proj1 ha)) u).
        -- exists 0. split;[change (0<2);lia|].
           split;[change (0<t+h);change (0<t) in ht;lia|].
           change (Challenge t a d j 0=true). now rewrite front_edge,u by exact ht.
      * apply (proj2 (start_law _ _ _ _)). intro w.
        assert (ok : exists j,j<m /\ (w 0<t+h -> Challenge t a d j (w 0)=false)).
        { destruct (le_lt_dec t (w 0)) as [p|p].
          - destruct (lt_dec (w 0) (t+h)) as [l|l].
            + destruct (each _ (conj p l)) as [j [q f]]. exists j. split;[assumption|].
              intro. exact (eq_trans (last _ _ _ _ _ p) f).
            + exists i. split;[assumption|]. intro. contradiction.
          - exists i. split;[assumption|]. intro. now rewrite front_edge,e by assumption. }
        destruct ok as [j [hj u]]. exists j. split;[exact hj|]. intros l hl r.
        change (l<1) in hl. replace l with 0 in * by lia. exact (u r).
Qed.

Lemma covered_iff t h m d (hm : 0<m) (hh : 0<h)
    (c : Silent t h m d \/ Strike t h m d) : Covered t h m d.
Proof.
  intros e same k price. apply (proj2 (spectrum_law t h m e k hh hm)).
  destruct c as [s|[x [hx f]]].
  - right. assert (v : Silent t h m e).
    { intros x i u hi. exact (eq_trans (eq_sym (same _ _ u hi)) (s x i u hi)). }
    exact (proj1 (quiet_law t h m e e k (fun _ _ _ _=>eq_refl) v) price).
  - left. assert (v : Strike t h m e).
    { exists x. split;[assumption|]. intros i hi.
      exact (eq_trans (eq_sym (same x i hx hi)) (f _ hi)). }
    exact (same_cost _ _ _ _ _ price (hit_law t h m e hm v)).
Qed.

Theorem boundary_law : BoundaryLaw.
Proof.
  intros t h m d hm ht hh. split;[|apply (covered_iff t h m d hm hh)].
  intro ok.
  destruct (silent_or t h m d) as [s|[x [hx [i [hi e]]]]];[left;assumption|].
  destruct (witness_or t h m d) as [v|all];[right;assumption|].
  assert (a : ~Silent t h m d).
  { intro s. pose proof (s x i hx hi) as q. unfold eqB,off in q. congruence. }
  assert (b : ~Strike t h m d).
  { intros [y [hy f]]. destruct (all y hy) as [l [hl u]].
    specialize (f l hl). unfold Miss,eqB,lit in f. congruence. }
  destruct (break_law t h m d hm ht a b) as [k [_ [same [match0 c]]]].
  destruct (proj1 (spectrum_law t h m _ two hh hm) (ok _ same two c)) as [bad|cost].
  - discriminate.
  - exact (False_rect _ (no_quote _ _ _ _ cost match0)).
Qed.

Theorem mixed_law : MixedLaw.
Proof.
  split.
  - apply covered_iff;[unfold two;lia|unfold two;lia|].
    right. exists 1. split;[unfold Hidden,both,leN,ltN,addN,one,two;lia|].
    intros i _. reflexivity.
  - intro c. assert (a : Hidden one two 2) by (unfold Hidden,both,leN,ltN,addN,one,two;lia).
    pose proof (c 2 0 1 a ltac:(unfold ltN,two;lia) ltac:(unfold ltN,two;lia)) as e.
    discriminate.
Qed.

Theorem empty_law : EmptyLaw.
Proof.
  intros t h d. split.
  - intros [e [_ [_ [i [hi _]]]]]. unfold ltN,zero in hi. lia.
  - intro k. split.
    + intros [e [a [_ c]]]. apply (proj1 (proj2 (Redactions.empty_law t h d) k)).
      exists e. exact (conj a c).
    + intro q. unfold eqN,zero in q. subst k. exists (Override t d off).
      split;[apply initial|]. split;[apply copies|]. apply Withheld.empty_law.
Qed.

Theorem no_hidden_law : NoHiddenLaw.
Proof.
  intros t m d. split;[apply match_law|]. intro k. split.
  - intros [e [a [_ c]]]. exists e. exact (conj a c).
  - intros [e [a c]]. exists e. split;[exact a|]. split;[|exact c].
    intros x i j [l v] hi hj. unfold ltN,leN,addN,zero in *. lia.
Qed.
