From Stdlib Require Import Reals Psatz List Bool.
Import ListNotations.
Open Scope R_scope.

Inductive Site := A | B | C | D | E.
Definition Samples := Site -> R -> Prop.
Definition Money := Site -> R.
Definition noise4 : R := 8966328349146363/100000000000000000000000.
Definition cut (i j : R) := noise4/(j-i)^2.
Definition price (i j k l : R) := cut i j + cut k l.
Definition close (x y : R) := Rabs (y-x) <= 5/100000.
Definition narrow (i j k l : R) :=
  i<j /\ j<=k /\ k<l /\ j-i<=379122/1000000000 /\ l-k<=3681/1000000.
Definition box (a : Site) (x : R) :=
  match a with
  | A => x<=330/1000
  | B => 4174002/10000000<=x /\ x<=4174343/10000000
  | C => 4178132/10000000<=x /\ x<=4178473/10000000
  | D => 10236656/10000000<=x /\ x<=10236843/10000000
  | E => 102736403/100000000<=x
  end.
Definition boxed (s : Samples) :=
  (forall a, exists x, s a x) /\ forall a x, s a x -> box a x.
Definition anchored (s : Samples) :=
  exists i j k l, s B i /\ s C j /\ s D k /\ s E l /\ narrow i j k l.
Definition glb (P : R -> Prop) (x : R) :=
  (forall u, P u -> x<=u) /\ (forall a, (forall u, P u -> a<=u) -> a<=x).
Definition edges (s : Samples) (b c d e : R) :=
  is_lub (s B) b /\ glb (s C) c /\ is_lub (s D) d /\ glb (s E) e.
Definition hasEdges (s : Samples) := exists b c d e, edges s b c d e.
Definition normal (m : Money) :=
  62534/100000 < m C /\ m C < 62535/100000 /\ forall a, m C<=m a.
Definition answer (a : Site) := match a with C | D => true | _ => false end.

Record Test := build {mark:R; fee:R; paid:0<=fee}.
Definition bit p x := if Rlt_dec (mark p) x then true else false.
Definition clear p x := noise4/4 <= fee p * (x-mark p)^2.
Inductive Tree (T : Type) := leaf (v:T) | ask (p:Test) (lo hi:Tree T).
Arguments leaf {T} _.
Arguments ask {T} _ _ _.
Fixpoint eval {T} (t : Tree T) (x:R) :=
  match t with leaf a=>a | ask p l r=>if bit p x then eval r x else eval l x end.
Fixpoint fees {T} (t : Tree T) (x:R) :=
  match t with leaf _=>0 | ask p l r=>fee p+(if bit p x then fees r x else fees l x) end.
Fixpoint ok {T} (t : Tree T) (x:R) :=
  match t with leaf _=>True | ask p l r=>clear p x /\ (if bit p x then ok r x else ok l x) end.
Fixpoint trail {T} (t : Tree T) (x:R) :=
  match t with leaf _=>[] | ask p l r=>bit p x::(if bit p x then trail r x else trail l x) end.
Definition funded (s : Samples) (m : Money) (a : R) (t : Tree bool) :=
  forall g x, s g x -> ok t x /\ eval t x=answer g /\ fees t x<=m g+a.
Definition can (s : Samples) (m : Money) (a : R) :=
  exists t, funded s m a t /\ exists x y, s C x /\ s D y /\ trail t x=trail t y.
Definition together (s : Samples) (m : Money) (a : R) :=
  exists t, funded s m a t /\ forall x, s C x -> forall y, s D y -> trail t x=trail t y.
Definition available (s : Samples) (m : Money) := exists t, funded s m 0 t.
Definition allSamples (p : Samples -> Prop) := forall s, boxed s -> p s.
Definition allMoney (p : Money -> Prop) := forall m, normal m -> p m.
Definition atEdges (s : Samples) (p : R -> R -> R -> R -> Prop) :=
  forall b c d e, edges s b c d e -> p b c d e.
Definition allR (p : R -> Prop) := forall x, p x.
Definition allReaders (p : forall T : Type, Tree T -> Prop) := forall T t, p T t.
Definition allFour (p : R -> R -> R -> R -> Prop) := forall i j k l, p i j k l.
Definition separates {T} (t : Tree T) (i j k l : R) :=
  ok t i /\ ok t j /\ ok t k /\ ok t l /\ eval t i<>eval t j /\ eval t k<>eval t l.
Definition shared {T} (t : Tree T) (x y : R) := trail t x=trail t y.
Definition ordered (i j k l : R) := i<j /\ j<=k /\ k<l.
Definition cheap {T} (t : Tree T) (x : R) := fees t x<62535/100000.
Definition covers (m : Money) (a z : R) := z<=m C+a.
Definition gives {T} (t : Tree T) (x z : R) := z<=fees t x.
Definition safeAt {T} (t : Tree T) (x : R) := ok t x.
Definition given (p q : Prop) := p -> q.
Definition both (p q : Prop) := p /\ q.
Definition deny (p : Prop) := ~p.
Definition iffP (p q : Prop) := p <-> q.
Definition below : R := 508355/100000000.
Definition above : R := 583/100000.
Definition barrier : R := 63043355/100000000.
Definition calibrated := exists s m, boxed s /\ anchored s /\ normal m.
Definition fixedTree p q :=
  ask p (ask q (leaf false) (leaf false)) (ask q (leaf true) (leaf false)).
Definition report (i : Site) :=
  match i with A | B => [false;false] | C | D => [true;false] | E => [true;true] end.
Definition flat (s : Samples) (m : Money) (a : R) :=
  exists p q, funded s m a (fixedTree p q) /\
    forall i x, s i x -> trail (fixedTree p q) x = report i /\ fees (fixedTree p q) x = fee p+fee q.

Definition FourLaw : Prop :=
  allReaders (fun _U t => allFour (fun i j k l => given (ordered i j k l)
    (given (separates t i j k l) (given (shared t j k)
      (gives t j (price i j k l))))))
.

Definition CloseLaw : Prop :=
  allReaders (fun _U t => allFour (fun i j k l => given (narrow i j k l)
    (given (separates t i j k l) (allR (fun x => allR (fun y =>
      given (both (safeAt t x) (safeAt t y))
        (given (both (close x j) (close y k)) (given (shared t x y)
          (gives t x barrier)))))))))
.

Definition ExtraLaw : Prop :=
  allReaders (fun _U t => allFour (fun i j k l => given (narrow i j k l)
    (given (separates t i j k l) (allR (fun x => allR (fun y =>
      given (both (safeAt t x) (safeAt t y))
        (given (both (close x j) (close y k)) (given (cheap t x)
          (deny (shared t x y))))))))))
.

Definition EdgeLaw : Prop :=
  allSamples (fun s => hasEdges s)
.

Definition ThresholdLaw : Prop :=
  allSamples (fun s => allMoney (fun m => atEdges s (fun b c d e =>
    allR (fun a => iffP (can s m a) (covers m a (price b c d e))))))
.

Definition JointLaw : Prop :=
  allSamples (fun s => allMoney (fun m => allR (fun a =>
    iffP (can s m a) (together s m a))))
.

Definition LimitLaw : Prop :=
  allSamples (fun s => allMoney (fun m => given (anchored s) (deny (can s m below))))
.

Definition GrantLaw : Prop :=
  allSamples (fun s => allMoney (fun m => together s m above))
.

Definition SeparateLaw : Prop :=
  allSamples (fun s => allMoney (fun m => available s m))
.

Definition WitnessLaw : Prop :=
  calibrated
.

Definition FlatLaw : Prop :=
  allSamples (fun s => allMoney (fun m => allR (fun a =>
    iffP (can s m a) (flat s m a))))
.

Lemma noise_pos : 0<noise4.
Proof.
  unfold noise4. lra.
Qed.

Lemma first_cut (p : Test) x y (a : bit p x=false) (b : bit p y=true)
    (ox : clear p x) (oy : clear p y) : noise4 <= fee p * (y-x)^2.
Proof.
  unfold bit in a,b. destruct (Rlt_dec (mark p) x) as [X|X]; [discriminate|].
  destruct (Rlt_dec (mark p) y) as [Y|Y]; [|discriminate].
  unfold clear in ox,oy.
  assert (Z : 0<=fee p) by apply paid.
  destruct (Rle_dec (mark p - x) (y - mark p)).
  - assert (small : 4*(x-mark p)^2<=(y-x)^2) by nra.
    pose proof (Rmult_le_compat_l _ _ _ Z small). lra.
  - assert (small : 4*(y-mark p)^2<=(y-x)^2) by nra.
    pose proof (Rmult_le_compat_l _ _ _ Z small). lra.
Qed.

Lemma nonnegative {U} (t : Tree U) x : 0<=fees t x.
Proof.
  induction t; cbn; [lra|]. destruct (bit p x); pose proof (paid p); lra.
Qed.

Lemma same_bill {U} (t : Tree U) x y (h : trail t x=trail t y) : fees t x=fees t y.
Proof.
  induction t as [a|p l L r R]; [reflexivity|]. cbn in *.
  destruct (bit p x),(bit p y);inversion h;f_equal;auto.
Qed.

Lemma same_answer {U} (t : Tree U) x y (h : trail t x=trail t y) : eval t x=eval t y.
Proof.
  induction t as [a|p l L r R]; [reflexivity|]. cbn in *.
  destruct (bit p x),(bit p y);inversion h;auto.
Qed.

Lemma zero_fee {U} (t : Tree U) x y : 0<=fees t x*(y-x)^2.
Proof.
  apply Rmult_le_pos; [apply nonnegative|pose proof (Rle_0_sqr (y-x));unfold Rsqr in *; lra].
Qed.

Lemma different {U} (t : Tree U) x y (ox : ok t x) (oy : ok t y)
    (D : trail t x<>trail t y) : noise4<=fees t x*(y-x)^2.
Proof.
  induction t as [a|p l L r R]; [exfalso;apply D;reflexivity|].
  cbn in *. destruct ox as [hx dx],oy as [hy dy].
  pose proof (Rmult_le_pos _ _ (paid p) (Rle_0_sqr (y-x))) as h. unfold Rsqr in h.
  destruct (bit p x) eqn:X, (bit p y) eqn:Y.
  - specialize (R dx dy ltac:(congruence)). lra.
  - pose proof (first_cut p y x Y X hy hx). pose proof (zero_fee r x y). lra.
  - pose proof (first_cut p x y X Y hx hy). pose proof (zero_fee l x y). lra.
  - specialize (L dx dy ltac:(congruence)). lra.
Qed.

Lemma divide_bill n r d (hd : 0<d) : n/d<=r <-> n<=r*d.
Proof.
  assert (E : n/d*d=n) by (field;lra). split;intro H.
  - apply (Rmult_le_compat_r d _ _ (Rlt_le _ _ hd)) in H. lra.
  - apply (Rmult_le_reg_r d _ _ hd). lra.
Qed.

Lemma split_price {U} (t : Tree U) x y (a : x<y) (ox : ok t x) (oy : ok t y)
    (D : eval t x<>eval t y) : cut x y<=fees t x.
Proof.
  unfold cut. apply (proj2 (divide_bill _ _ ((y-x)^2) ltac:(nra))).
  apply (different t x y ox oy). intro h. exact (D (same_answer t x y h)).
Qed.

Lemma mark_price p x y (a : x<y) (X : bit p x=false) (Y : bit p y=true)
    (hx : clear p x) (hy : clear p y) : cut x y<=fee p.
Proof.
  unfold cut. apply (proj2 (divide_bill _ _ ((y-x)^2) ltac:(nra))).
  exact (first_cut p x y X Y hx hy).
Qed.

Lemma order_bit p x y (l : x<=y) (H : bit p x=true) : bit p y=true.
Proof.
  unfold bit in *. destruct (Rlt_dec (mark p) x), (Rlt_dec (mark p) y); try lra;congruence.
Qed.

Theorem four_law : FourLaw.
Proof.
  intros U t i j k l [ij [jk kl]].
  unfold separates,shared,gives,price.
  induction t as [a|p low L high H];intros [oi [oj [ok' [ol [diff1 diff2]]]]] pair;
    [exfalso;apply diff1;reflexivity|].
  cbn in *.
  destruct oi as [ci di],oj as [cj dj],ok' as [ck dk],ol as [cl dl].
  pose proof (paid p).
  destruct (bit p j) eqn:J, (bit p k) eqn:K; try discriminate.
  - assert (F : bit p l=true) by exact (order_bit _ _ _ (Rlt_le _ _ kl) K).
    rewrite F in dl,diff2.
    destruct (bit p i) eqn:I.
    + specialize (H (conj di (conj dj (conj dk (conj dl (conj diff1 diff2))))) ltac:(congruence)).
      lra.
    + pose proof (mark_price p i j ij I J ci cj).
      pose proof (split_price high k l kl dk dl diff2).
      pose proof (same_bill high j k ltac:(congruence)). lra.
  - assert (F : bit p i=false).
    { destruct (bit p i) eqn:I; [|reflexivity].
      pose proof (order_bit _ _ _ (Rlt_le _ _ ij) I). congruence. }
    rewrite F in di,diff1.
    destruct (bit p l) eqn:P.
    + pose proof (mark_price p k l kl K P ck cl).
      pose proof (split_price low i j ij di dj diff1).
      assert (z : trail low i<>trail low j) by (intro h;apply diff1;exact (same_answer _ _ _ h)).
      pose proof (different low j i dj di ltac:(congruence)).
      assert (Z : cut i j <= fees low j).
      { unfold cut. apply (proj2 (divide_bill _ _ ((j-i)^2) ltac:(nra))). lra. }
      lra.
    + specialize (L (conj di (conj dj (conj dk (conj dl (conj diff1 diff2))))) ltac:(congruence)).
      lra.
Qed.

Lemma positive_sq x y (e:x<y) : 0<(y-x)^2.
Proof.
  apply pow_lt. lra.
Qed.

Lemma lower_cut x y a f (xy : x<y) (gap : y-x<=a) (pos : 0<=f)
    (cost : f*a^2<=noise4) : f<=cut x y.
Proof.
  pose proof (positive_sq x y xy) as H.
  assert (l : (y-x)^2<=a^2) by nra.
  pose proof (Rmult_le_compat_l _ _ _ pos l).
  apply (Rmult_le_reg_r _ _ _ H). unfold cut.
  replace (noise4/(y-x)^2*(y-x)^2) with noise4 by (field;lra). lra.
Qed.

Lemma lower i j k l (h : narrow i j k l) : barrier<=price i j k l.
Proof.
  destruct h as [ij [_ [kl [X Y]]]].
  pose proof (lower_cut _ _ _ (62381622/100000000) ij X ltac:(lra) ltac:(unfold noise4;lra)).
  pose proof (lower_cut _ _ _ (661733/100000000) kl Y ltac:(lra) ltac:(unfold noise4;lra)).
  unfold barrier,price. lra.
Qed.

Lemma short {U} (t : Tree U) x y (ox : ok t x) (oy : ok t y)
    (low : fees t x<=1) (near : close x y) : trail t x=trail t y.
Proof.
  destruct (list_eq_dec Bool.bool_dec (trail t x) (trail t y)) as [e|n];[exact e|].
  exfalso. pose proof (different t x y ox oy n) as P.
  unfold close in near.
  assert (small : -(5/100000)<=y-x<=5/100000).
  { pose proof (Rle_abs (y-x)). pose proof (Rle_abs (-(y-x))).
    rewrite Rabs_Ropp in H0. lra. }
  assert (G : (y-x)^2<=(5/100000)^2) by nra.
  pose proof (Rmult_le_compat_l _ _ _ (nonnegative t x) G).
  unfold noise4 in P. lra.
Qed.

Theorem close_law : CloseLaw.
Proof.
  intros U t i j k l narrowHere sep x y [X Y] [a b] tie.
  unfold shared in tie. unfold gives. destruct (Rle_dec (fees t x) 1) as [low|big];
    [|unfold barrier; lra].
  pose proof (same_bill t _ _ tie) as val.
  pose proof (short t x j X (proj1 (proj2 sep)) low a) as T.
  pose proof (short t y k Y (proj1 (proj2 (proj2 sep))) ltac:(lra) b) as V.
  assert (order : ordered i j k l) by (unfold ordered,narrow in *;tauto).
  assert (path : shared t j k) by (unfold shared;congruence).
  pose proof (four_law U t i j k l order sep path) as priceHere.
  unfold gives in priceHere. pose proof (same_bill _ _ _ T).
  pose proof (lower _ _ _ _ narrowHere). lra.
Qed.

Theorem extra_law : ExtraLaw.
Proof.
  intros U t i j k l n sep x y safe near low tie.
  pose proof (close_law U t i j k l n sep x y safe near tie) as K.
  unfold gives,barrier in K. unfold cheap in low. lra.
Qed.

Lemma has_lower (s : R -> Prop) (ne : exists x, s x) (lo : R)
    (low : forall x, s x -> lo<=x) : exists c, glb s c.
Proof.
  set (T:=fun x=>s (-x)).
  assert (upper : bound T).
  { exists (-lo). intros x hx. specialize (low (-x) hx). lra. }
  destruct ne as [x hx].
  assert (exists y, T y) as live by (exists (-x);unfold T;now rewrite Ropp_involutive).
  destruct (completeness T upper live) as [u [U M]].
  exists (-u). split.
  - intros y hy. specialize (U (-y) ltac:(unfold T; now rewrite Ropp_involutive)). lra.
  - intros z H. assert (q : is_upper_bound T (-z)).
    { intros y hy. specialize (H (-y) hy). lra. }
    specialize (M (-z) q). lra.
Qed.

Theorem edge_law : EdgeLaw.
Proof.
  intros s [live bounds].
  destruct (completeness (s B) (ex_intro (is_upper_bound (s B)) (4174343/10000000)
    (fun x X=>proj2 (bounds B x X))) (live B)) as [b L].
  destruct (has_lower (s C) (live C) (4178132/10000000)
    (fun x X=>proj1 (bounds C x X))) as [c G].
  destruct (completeness (s D) (ex_intro (is_upper_bound (s D)) (10236843/10000000)
    (fun x X=>proj2 (bounds D x X))) (live D)) as [d H].
  destruct (has_lower (s E) (live E) (102736403/100000000)
    (fun x X=>bounds E x X)) as [e F].
  exists b,c,d,e. exact (conj L (conj G (conj H F))).
Qed.

Definition rails b c d e :=
  4174002/10000000<=b<=4174343/10000000 /\
  4178132/10000000<=c<=4178473/10000000 /\
  10236656/10000000<=d<=10236843/10000000 /\ 102736403/100000000<=e.

Lemma bounds s b c d e (h : boxed s) (p : edges s b c d e) : rails b c d e.
Proof.
  destruct h as [live band].
  destruct p as [[ub mb] [[lc mc] [[ud md] [le me]]]].
  destruct (live B) as [i I]. destruct (live C) as [j J]. destruct (live D) as [k K].
  unfold rails. repeat split.
  - eapply Rle_trans; [exact (proj1 (band B _ I))|exact (ub _ I)].
  - apply mb. intros x X. exact (proj2 (band B x X)).
  - apply mc. intros x X. exact (proj1 (band C x X)).
  - eapply Rle_trans; [exact (lc _ J)|exact (proj2 (band C _ J))].
  - eapply Rle_trans; [exact (proj1 (band D _ K))|exact (ud _ K)].
  - apply md. intros x X. exact (proj2 (band D x X)).
  - apply me. intros x X. exact (band E x X).
Qed.

Lemma upper_cut x y a f (p : 0<a) (gap : a<=y-x) (pos : 0<=f)
    (cost : noise4<=f*a^2) : cut x y<=f.
Proof.
  unfold cut. apply (proj2 (divide_bill _ _ _ (positive_sq x y ltac:(lra)))).
  eapply Rle_trans; [exact cost|]. apply Rmult_le_compat_l; [exact pos|nra].
Qed.

Lemma top_price b c d e (h : rails b c d e) : price b c d e <= 63117/100000.
Proof.
  unfold rails in h.
  pose proof (upper_cut b c (3789/10000000) (624548/1000000)
    ltac:(lra) ltac:(lra) ltac:(lra) ltac:(unfold noise4;lra)).
  pose proof (upper_cut d e (367973/100000000) (6622/1000000)
    ltac:(lra) ltac:(lra) ltac:(lra) ltac:(unfold noise4;lra)).
  unfold price. lra.
Qed.

(* Turn a uniform price ceiling into a uniform gap. The order property
   of each endpoint transfers that gap even for open intervals. *)
Lemma limit_cut (L H : R->Prop) u v z (left : is_lub L u) (right : glb H v)
    (l : exists i,L i) (h : exists j,H j) (order : u<v)
    (cost : forall i, L i -> forall j, H j -> cut i j <= z) :
    cut u v<=z.
Proof.
  destruct left as [ub mb]. destruct right as [lc mc].
  destruct l as [x hx]. destruct h as [y hy].
  assert (pos : 0<z).
  { eapply Rlt_le_trans; [|exact (cost x hx y hy)]. unfold cut.
    apply Rdiv_lt_0_compat; [exact noise_pos|].
    apply positive_sq. specialize (ub x hx). specialize (lc y hy). lra. }
  set (r:=sqrt (noise4/z)).
  assert (E : r^2=noise4/z).
  { unfold r. rewrite <- Rsqr_pow2. apply Rsqr_sqrt. left.
    apply Rdiv_lt_0_compat; [exact noise_pos|exact pos]. }
  assert (G : r<=v-u).
  { assert (A : u<=v-r).
    { apply mb. intros i I.
      assert (B : i+r<=v).
      { apply mc. intros j J.
        pose proof (ub i I). pose proof (lc j J).
        assert (K : noise4 <= z*(j-i)^2).
        { apply (proj1 (divide_bill _ _ _ (positive_sq i j ltac:(lra)))). exact (cost i I j J). }
        assert (b : r^2<=(j-i)^2).
        { rewrite E. apply (proj2 (divide_bill _ _ _ pos)). lra. }
        nra. }
      lra. }
    lra. }
  pose proof (sqrt_pos (noise4/z)) as R0. fold r in R0.
  assert (T : noise4 / z <= (v-u)^2) by (rewrite <- E;nra).
  apply (proj1 (divide_bill _ _ _ pos)) in T.
  unfold cut. apply (proj2 (divide_bill _ _ _ (positive_sq _ _ order))). lra.
Qed.

Lemma required s m a b c d e (h : boxed s) (p : edges s b c d e) (r : can s m a) :
    price b c d e <= m C+a.
Proof.
  pose proof (bounds _ _ _ _ _ h p) as rail.
  destruct (Rle_dec 1 (m C+a)) as [enough|small].
  { pose proof (top_price _ _ _ _ rail). lra. }
  unfold rails in rail. destruct p as [ub [lc [ud le]]].
  destruct h as [live label].
  destruct r as [t [P [x [y [X [Y tie]]]]]].
  destruct (P C x X) as [ox [_ fx]]. destruct (P D y Y) as [oy _].
  pose proof (same_bill _ _ _ tie) as same.
  assert (tx : forall j, s C j -> trail t x=trail t j).
  { intros j J. apply short; [exact ox|exact (proj1 (P C j J))|lra|].
    pose proof (label C x X) as p1. pose proof (label C j J) as p2.
    cbn [box] in p1,p2. apply Rabs_le. lra. }
  assert (ty : forall k, s D k -> trail t y=trail t k).
  { intros k K. apply short; [exact oy|exact (proj1 (P D k K))|lra|].
    pose proof (label D y Y) as p1. pose proof (label D k K) as p2.
    cbn [box] in p1,p2. apply Rabs_le. lra. }
  assert (L : cut b c <= m C+a - cut d e).
  { apply (limit_cut _ _ _ _ _ ub lc (live B) (live C) ltac:(lra)).
    intros i I j J.
    assert (R : cut d e<=m C+a-cut i j).
    { apply (limit_cut _ _ _ _ _ ud le (live D) (live E) ltac:(lra)).
      intros k K l L0.
      destruct (P B i I) as [oi [ei _]]. destruct (P C j J) as [oj [ej fj]].
      destruct (P D k K) as [ok' [ek _]]. destruct (P E l L0) as [ol [el _]].
      assert (sep : separates t i j k l).
      { cbn [answer] in ei,ej,ek,el. unfold separates. repeat split; assumption || congruence. }
      assert (ord : ordered i j k l).
      { pose proof (label B i I) as W. pose proof (label C j J) as X'.
        pose proof (label D k K) as Y'. pose proof (label E l L0) as Z.
        cbn [box] in W,X',Y',Z. unfold ordered. lra. }
      assert (pair : shared t j k) by (unfold shared; specialize (tx j J); specialize (ty k K);congruence).
      pose proof (four_law bool t i j k l ord sep pair) as bothFees.
      unfold gives,price in bothFees. lra. }
    lra. }
  unfold price. lra.
Qed.

Lemma charge_nonneg u v : 0<=cut u v.
Proof.
  unfold cut,Rdiv. apply Rmult_le_pos; [left;exact noise_pos|].
  destruct (Req_dec (v-u) 0) as [eq|ne].
  - rewrite eq. replace (0^2) with 0 by ring. rewrite Rinv_0. lra.
  - left. apply Rinv_0_lt_compat. pose proof (Rle_0_sqr (v-u)).
    unfold Rsqr in H. pose proof (pow_nonzero _ 2 ne). lra.
Qed.

Definition gate u v := build ((u+v)/2) (cut u v) (charge_nonneg u v).

Lemma halfway u v (p : u<v) : cut u v * ((v-u)/2)^2 = noise4/4.
Proof.
  unfold cut. field. lra.
Qed.

Lemma go_left u v x (p : u<v) (l : x<=u) :
    bit (gate u v) x=false /\ clear (gate u v) x.
Proof.
  unfold bit,clear. cbn [gate mark fee]. split.
  - destruct (Rlt_dec ((u+v)/2) x); [lra|reflexivity].
  - rewrite <- (halfway _ _ p). apply Rmult_le_compat_l.
    + apply charge_nonneg.
    + nra.
Qed.

Lemma go_right u v x (p : u<v) (l : v<=x) :
    bit (gate u v) x=true /\ clear (gate u v) x.
Proof.
  unfold bit,clear. cbn [gate mark fee]. split.
  - destruct (Rlt_dec ((u+v)/2) x); [reflexivity|lra].
  - rewrite <- (halfway _ _ p). apply Rmult_le_compat_l.
    + apply charge_nonneg.
    + nra.
Qed.

Definition common b c d e :=
  ask (gate b c) (leaf false) (ask (gate d e) (leaf true) (leaf false)).

Lemma mid b c d e x (R : rails b c d e) (l : c<=x) (u : x<=d) :
    ok (common b c d e) x /\ eval (common b c d e) x=true /\
    fees (common b c d e) x<=price b c d e /\ trail (common b c d e) x=[true;false].
Proof.
  unfold rails in R.
  destruct (go_right b c x ltac:(lra) l) as [p P].
  destruct (go_left d e x ltac:(lra) u) as [q Q].
  cbn [common ok eval fees trail]. rewrite p,q. cbn [gate fee].
  unfold price. repeat split; try assumption;try lra.
Qed.

Lemma enough_money s m a b c d e (h : boxed s) (n : normal m)
    (p : edges s b c d e) (bill : price b c d e <= m C + a) : together s m a.
Proof.
  pose proof (bounds _ _ _ _ _ h p) as R.
  destruct p as [[ub _] [[lc _] [[ud _] [le _]]]].
  destruct h as [live label].
  assert (Crange : forall x,s C x -> c<=x<=d).
  { intros x X. split; [exact (lc _ X)|].
    pose proof (label _ _ X) as H. cbn [box] in H. unfold rails in R. lra. }
  assert (Drange : forall y,s D y -> c<=y<=d).
  { intros y Y. split; [|exact (ud _ Y)].
    pose proof (label _ _ Y) as H. cbn [box] in H. unfold rails in R. lra. }
  exists (common b c d e). split.
  - intros site x X.
    pose proof (proj2 (proj2 n) site) as paidSite.
    assert (L : x<=b -> ok (common b c d e) x /\ eval (common b c d e) x=false /\
             fees (common b c d e) x<=m site+a).
    { intro lx. unfold rails in R. destruct (go_left b c x ltac:(lra) lx) as [l g].
      cbn [common ok eval fees]. rewrite l. cbn [gate fee].
      unfold price in bill. pose proof (charge_nonneg d e). repeat split; try assumption; lra. }
    assert (M : c<=x<=d -> ok (common b c d e) x /\ eval (common b c d e) x=true /\
             fees (common b c d e) x<=m site+a).
    { intros [lx ux]. destruct (mid _ _ _ _ _ R lx ux) as [p [q [v _]]].
      split; [exact p|]. split; [exact q|]. lra. }
    destruct site.
    + apply L. pose proof (label _ _ X) as H. cbn [box] in H. unfold rails in R. lra.
    + exact (L (ub _ X)).
    + exact (M (Crange _ X)).
    + exact (M (Drange _ X)).
    + specialize (le x X). unfold rails in R.
      destruct (go_right b c x ltac:(lra) ltac:(lra)) as [g G].
      destruct (go_right d e x ltac:(lra) le) as [k K].
      cbn [common ok eval fees answer]. rewrite g,k. cbn [gate fee].
      unfold price in bill. repeat split;try assumption; lra.
  - intros x X y Y. destruct (Crange x X) as [a1 a2]. destruct (Drange y Y) as [b1 b2].
    rewrite (proj2 (proj2 (proj2 (mid _ _ _ _ _ R a1 a2)))),
            (proj2 (proj2 (proj2 (mid _ _ _ _ _ R b1 b2)))). reflexivity.
Qed.

Lemma some_shared s m a (h : boxed s) (t : together s m a) : can s m a.
Proof.
  destruct (proj1 h C) as [x X]. destruct (proj1 h D) as [y Y].
  destruct t as [reader [P K]]. exists reader. split;[exact P|].
  exists x,y. exact (conj X (conj Y (K x X y Y))).
Qed.

Theorem threshold_law : ThresholdLaw.
Proof.
  intros s h m n b c d e p a. split.
  - exact (required _ _ _ _ _ _ _ h p).
  - intro M. exact (some_shared _ _ _ h (enough_money _ _ _ _ _ _ _ h n p M)).
Qed.

Theorem joint_law : JointLaw.
Proof.
  intros s h m n a. destruct (edge_law s h) as [b [c [d [e p]]]].
  split; [|exact (some_shared _ _ _ h)]. intro z.
  apply (enough_money _ _ _ _ _ _ _ h n p).
  exact (required _ _ _ _ _ _ _ h p z).
Qed.

Theorem limit_law : LimitLaw.
Proof.
  intros s h m n [i [j [k [l [I [J [K [L small]]]]]]]] canPay.
  destruct (proj1 (joint_law s h m n below) canPay) as [t [P path]].
  destruct (P B i I) as [oi [ei _]]. destruct (P C j J) as [oj [ej amount]].
  destruct (P D k K) as [ok' [ek _]]. destruct (P E l L) as [ol [el _]].
  assert (sep : separates t i j k l).
  { cbn [answer] in ei,ej,ek,el. unfold separates. repeat split; assumption || congruence. }
  assert (ord : ordered i j k l) by (unfold ordered,narrow in *;tauto).
  pose proof (four_law bool t i j k l ord sep (path j J k K)) as cost.
  pose proof (lower _ _ _ _ small). unfold gives in cost. unfold normal in n.
  unfold barrier,below in *. lra.
Qed.

Theorem grant_law : GrantLaw.
Proof.
  intros s h m n. destruct (edge_law s h) as [b [c [d [e p]]]].
  apply (enough_money _ _ _ _ _ _ _ h n p).
  pose proof (top_price b c d e (bounds _ _ _ _ _ h p)).
  unfold above. unfold normal in n. lra.
Qed.

Definition first := gate (4174343/10000000) (4178132/10000000).
Definition second := gate (10236843/10000000) (102736403/100000000).
Definition middle := gate (4178473/10000000) (10236656/10000000).
Definition splitPlan :=
  ask middle (ask first (leaf false) (leaf true)) (ask second (leaf true) (leaf false)).

Lemma bill_left : fee middle + fee first<=62534/100000.
Proof.
  cbn [middle first gate fee]. unfold cut,noise4. lra.
Qed.
Lemma bill_right : fee middle + fee second<=62534/100000.
Proof.
  cbn [middle second gate fee]. unfold cut,noise4. lra.
Qed.

Lemma split_correct g x (h : box g x) :
    ok splitPlan x /\ eval splitPlan x=answer g /\ fees splitPlan x<=62534/100000.
Proof.
  assert (away : x<=4174343/10000000 -> ok splitPlan x /\ eval splitPlan x=false /\
      fees splitPlan x<=62534/100000).
  { intro hx.
    destruct (go_left (4178473/10000000) (10236656/10000000) x ltac:(lra) ltac:(lra)) as [i I].
    destruct (go_left (4174343/10000000) (4178132/10000000) x ltac:(lra) hx) as [j J].
    fold middle in i,I. fold first in j,J. cbn [splitPlan ok fees eval].
    rewrite i,j. pose proof bill_left. repeat split;try assumption;lra. }
  destruct g;cbn [box] in h.
  - apply away. lra.
  - apply away. lra.
  - destruct (go_left (4178473/10000000) (10236656/10000000) x ltac:(lra) ltac:(lra)) as [i I].
    destruct (go_right (4174343/10000000) (4178132/10000000) x ltac:(lra) ltac:(lra)) as [j J].
    fold middle in i,I. fold first in j,J. cbn [splitPlan ok fees eval answer].
    rewrite i,j. pose proof bill_left. repeat split;try assumption;lra.
  - destruct (go_right (4178473/10000000) (10236656/10000000) x ltac:(lra) ltac:(lra)) as [i I].
    destruct (go_left (10236843/10000000) (102736403/100000000) x ltac:(lra) ltac:(lra)) as [j J].
    fold middle in i,I. fold second in j,J. cbn [splitPlan ok fees eval answer].
    rewrite i,j. pose proof bill_right. repeat split;try assumption;lra.
  - destruct (go_right (4178473/10000000) (10236656/10000000) x ltac:(lra) ltac:(lra)) as [i I].
    destruct (go_right (10236843/10000000) (102736403/100000000) x ltac:(lra) ltac:(lra)) as [j J].
    fold middle in i,I. fold second in j,J. cbn [splitPlan ok fees eval answer].
    rewrite i,j. pose proof bill_right. repeat split;try assumption;lra.
Qed.

Theorem separate_law : SeparateLaw.
Proof.
  intros s h m n. exists splitPlan. intros g x X.
  destruct (split_correct g x (proj2 h g x X)) as [a [b c]].
  split; [exact a|]. split; [exact b|].
  pose proof (proj1 n). pose proof (proj2 (proj2 n) g). lra.
Qed.

Theorem witness_law : WitnessLaw.
Proof.
  exists box,(fun _=>625345/1000000).
  split.
  - split.
    + intros g. destruct g.
      * exists (329/1000). cbn [box]. lra.
      * exists (4174343/10000000). cbn [box]. lra.
      * exists (4178132/10000000). cbn [box]. lra.
      * exists (10236843/10000000). cbn [box]. lra.
      * exists (102736403/100000000). cbn [box]. lra.
    + intros g x hx. exact hx.
  - split.
    + exists (4174343/10000000),(4178132/10000000),(10236843/10000000),(102736403/100000000).
      cbn [box]. unfold narrow. lra.
    + unfold normal. repeat split;intros;lra.
Qed.

Definition front (i : Site) := match i with A | B => false | _ => true end.
Definition back (i : Site) := match i with E => true | _ => false end.

Lemma flat_route s b c d e (h : boxed s) (p : edges s b c d e)
   i x (X : s i x) :
   (bit (gate b c) x=front i /\ clear (gate b c) x) /\
   (bit (gate d e) x=back i /\ clear (gate d e) x).
Proof.
  pose proof (bounds _ _ _ _ _ h p) as railsHere. unfold rails in railsHere.
  destruct p as [[ub _] [[lc _] [[ud _] [le _]]]].
  pose proof (proj2 h _ _ X) as H. destruct i; cbn [box] in H; split.
  - apply go_left; lra.
  - apply go_left; lra.
  - apply go_left; [lra|exact (ub x X)].
  - apply go_left; lra.
  - apply go_right; [lra|exact (lc x X)].
  - apply go_left; lra.
  - apply go_right; lra.
  - apply go_left; [lra|exact (ud x X)].
  - apply go_right; lra.
  - apply go_right; [lra|exact (le x X)].
Qed.

Theorem flat_law : FlatLaw.
Proof.
  intros s h m n a. split.
  - intro pair. destruct (edge_law s h) as [b [c [d [e p]]]].
    pose proof (required _ _ _ _ _ _ _ h p pair) as value.
    exists (gate b c),(gate d e). split.
    + intros i x X.
      destruct (flat_route _ _ _ _ _ h p i x X) as [[u v] [w z]].
      assert (cost : fee (gate b c)+fee (gate d e)<=m i+a).
      { pose proof (proj2 (proj2 n) i). cbn [fee gate]. unfold price in value. lra. }
      cbn [fixedTree ok eval fees]. rewrite u,w. destruct i;
        cbn [front back answer];repeat split;try assumption; lra.
    + intros i x X.
      destruct (flat_route _ _ _ _ _ h p i x X) as [[u v] [w z]].
      cbn [fixedTree trail fees]. rewrite u,w.
      destruct i; cbn [front back report]; (split; [reflexivity|lra]).
  - intros [p [q [P paths]]].
    apply (some_shared _ _ _ h). exists (fixedTree p q). split; [exact P|].
    intros x X y Y. rewrite (proj1 (paths C _ X)),(proj1 (paths D _ Y)). reflexivity.
Qed.

(* A separate rational evaluation after the pulse modes have been fixed.
   Lean discharges the physical mode and reachability obligations. *)
From Stdlib Require Import QArith.
Local Open Scope Q_scope.

Definition loQ : Q := 72973525632 # 10000000000000.
Definition hiQ : Q := 72973525654 # 10000000000000.
Definition supply (large:bool) :=
  let q := if large then loQ else hiQ in (1-q*q)/(2*q) - 68.
Definition speedQ := 999409250000 # 1000000000000.
Definition unitQ := (81871057880 # 1000000000000) * loQ.
Definition slope (i:nat) := (i=?1)%nat || (i=?14)%nat || (i=?16)%nat.
Definition dry (a b:bool) (i:nat) :=
  (a && (i=?14)%nat) || (b && (i=?15)%nat) || (negb (slope i) && Nat.even i).
Definition partial (a b:bool) (i:nat) :=
  negb (dry a b i) && slope i && negb (b && (i=?16)%nat).
Definition signed (hi:bool) (delta:Q) := if hi then delta else -delta.

Fixpoint wingQ (a b large:bool) (n:nat) (hi:bool) : Q :=
  match n with
  | O => 0
  | S i =>
    let flip := partial a b i in
    let old := wingQ a b large i (if flip then negb hi else hi) in
    let u := speedQ*old+supply large in
    let ripple := signed hi (1 # 2000000000) in
    let opening := 1 + signed hi (1 # 1000000000) in
    if dry a b i then u else if flip then 25*opening-24*u+ripple else u-1+ripple
  end.

Fixpoint fundsQ (n:nat) : Q :=
  match n with
  | O => 0
  | S i => speedQ*(fundsQ i + (if dry false false i then 68 else 64)*unitQ)
  end.

Definition meterQ (x y:Q) :=
  (8966328349146363 # 100000000000000000000000)/((y-x)*(y-x)).
Definition supplementQ :=
  let b:=wingQ false false true 17 true in
  let c:=wingQ false false false 17 false in
  let d:=wingQ false true true 17 true in
  let e:=wingQ true true true 17 false in
  meterQ b c + meterQ d e - fundsQ 16.

Theorem digits :
  (5092687910083 # 1000000000000000)<supplementQ /\
  supplementQ<(5092687910084 # 1000000000000000).
Proof.
  vm_compute. split;reflexivity.
Qed.
