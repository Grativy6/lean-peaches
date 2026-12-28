From Stdlib Require Import Reals Psatz ZArith PeanoNat Arith List.
Require Import OddArithmetic InverseOdd OddProducts RowScale ShortPrice Response.
Open Scope R_scope.

Lemma room t : (2<=t)%nat -> (3*t+3<=2*(width t-1))%nat.
Proof.
  intro lo. induction lo as [|t l h].
  - change (3*2+3<=2*(8-1))%nat. lia.
  - unfold width in *. rewrite (du (S t)). lia.
Qed.
Lemma record t k n x : S k=width t -> S n=(width t*x)%nat ->
 INR (ways n k)=U (S t)*INR x*base t x.
Proof.
  intros a b. pose proof (p_pos t). unfold width in a,b.
  replace k with (2*(power t-1)+1)%nat by (rewrite du in a;lia).
  rewrite meter_eq. replace (S (power t-1)) with (power t) by lia.
  rewrite b,mult_INR. unfold base,branch,wave,point,meter.
  rewrite !Nat.mul_0_r. reflexivity.
Qed.

Lemma atTwo t k : S k=width t -> (2<=t)%nat ->
  scaled (U t*U t*2) (base t 2).
Proof.
  intros S_ lower.
  assert (h:(2*k+1+1=width t*2)%nat) by lia.
  pose proof (record t k (2*k+1) 2 S_ ltac:(lia)) as a.
  pose proof (complement (2*k+1) k k ltac:(lia)) as midpoint.
  replace (2*k+1)%nat with (S (2*k)) in midpoint by lia. rewrite du in midpoint.
  assert (p: ways (2*k+1) k=power (2*k)).
  { replace (2*k+1)%nat with (S (2*k)) by lia. lia. }
  rewrite p in a. fold (U (2*k)) in a.
  pose proof (room t lower) as low.
  destruct (u_scale (3*t+3) (2*k) ltac:(lia)) as [z [whole_ eq]].
  exists z. split; [exact whole_|].
  apply (cancel (U (S t)*INR 2));[apply Rmult_lt_0_compat;[apply pos|apply lt_0_INR;lia]|].
  rewrite <-a,eq.
  replace (3*t+3)%nat with ((S t+1)+(t+t+1))%nat by lia.
  rewrite (times (S t+1) (t+t+1)),(times (S t) 1),(times (t+t) 1),(times t t).
  change (U 1) with (INR 2). change (INR 2) with 2. ring.
Qed.

Lemma calibration t x y : (2<=t)%nat -> related x y ->
  exists z,one z /\
   base t x-base t y=U (S t+t-2)*(INR x-INR y)*z.
Proof.
  intros lo rel.
  destruct (wave_response (S t) t (Nat.le_refl _)) as [f [[sf _] response]].
  destruct (response x y (or_intror rel)) as [g [[sg _] pair]].
  assert (two:related 2 0) by (exists 1%nat;reflexivity).
  destruct (response 2%nat O (or_intror two)) as [s [[ss _] val]].
  exists (f O+2*g O). split; [|exact (pair O)].
  apply odd_add;[|apply sg].
  destruct (harmonic_normal t) as [h [_ [unit_ odd_]]].
  pose proof (val O) as e. rewrite start,odd_ in e.
  assert (e0:S (width t-1)=width t) by (pose proof (width_ge t);lia).
  destruct (atTwo t _ e0 lo) as [z [w a]].
  fold (base t 2) in e. rewrite a in e.
  replace (INR 2-INR 0) with 2 in e by (cbn;ring).
  replace (U (S t+t-2) * 2) with (U t*U t) in e
    by (rewrite <-times,(Rmult_comm _ 2),<-twice;f_equal;lia).
  assert (v: 2*z-h O=f O+2*s O).
  { apply (cancel (U t*U t));[apply Rmult_lt_0_compat;apply pos|]. nra. }
  destruct (unit_ O) as [r [u c]].
  exists (z-s O-r-1). split;[repeat apply minus_in;auto using one_in|lra].
Qed.


Lemma universal t x : candidate t x ->
 exists a,x=(2*a+1)%nat \/ x=(2*(2*a+1))%nat.
Proof.
  intros [live allowed].
  assert (ht:(width t-1< power (S t))%nat) by (unfold width;pose proof (p_pos (S t));lia).
  destruct (odd_cover _ _ ht) as [c dvd].
  assert (q:Nat.divide x (2*(2*c+1))).
  { apply (proj1 (Nat.mul_divide_cancel_l _ _ (width t) ltac:(pose proof (width_ge t);lia))).
    apply Nat.divide_trans with (4*common (width t-1))%nat; [assumption|].
    replace (width t * (2*(2*c+1)))%nat with (4*(power t*(2*c+1)))%nat
        by (unfold width;rewrite du;ring).
    apply Nat.mul_divide_mono_l;assumption. }
  destruct q as [v e].
  destruct (parity x) as [m [a|a]];[|exists m;left;assumption].
  destruct (parity m) as [b [z|z]];[|exists b;right;lia].
  rewrite a,z in e. assert ((2*c+1)%nat=(2*(v*b))%nat) by nia. lia.
Qed.

Lemma full t k n x : S k=width t -> S n=(width t*x)%nat ->
 candidate t x -> hit n k ->
 scaled (U (2*k)) (U (t+2)*base t x).
Proof.
  intros size row win power_.
  pose proof (proj2 (half_count n k power_)) as big.
  pose proof (divide_u (2*k) (2*k) _ (Nat.le_refl _) big) as ok.
  rewrite (record t k n x size row) in ok.
  replace (t+2)%nat with (S (S t)) by lia. rewrite (twice (S t)).
  destruct (universal t x win) as [a [eq|eq]].
  - pose proof (scaled_prod _ _ _ ok (odd_in _ (odd_inverse a))) as q.
    pose proof (scaled_prod _ _ _ q two_in) as paid.
    rewrite eq in paid at 1.
    replace (2*U (S t)*base t x) with
      (U (S t)*INR (2*a+1)*base t x * /INR (2*a+1)*2) by (field;apply not_0_INR;lia).
    exact paid.
  - pose proof (scaled_prod _ _ _ ok (odd_in _ (odd_inverse a))) as q.
    rewrite eq in q at 1. rewrite mult_INR in q.
    change (INR 2) with 2 in q.
    replace (2*U (S t)*base t x) with
      (U (S t)*(2*INR (2*a+1))*base t x * /INR (2*a+1)) by (field;apply not_0_INR;lia).
    exact q.
Qed.

Lemma lower t s z : one z -> (s<t)%nat -> ~scaled (U t) (U s*z).
Proof.
  intros u l [y [v eq]]. apply (exact_odd _ u).
  replace (U t) with (2*U s*U (t-S s)) in eq
    by (rewrite <-twice,<-times;f_equal;lia).
  exists (U (t-S s)*y). split; [apply prod_in;auto using Uint|].
  apply (cancel (U s) _ _ (pos s)). nra.
Qed.

Lemma from_Z n t z : one z -> scaled (U t) (INR n*z) -> Nat.divide (power t) n.
Proof.
  intros one_ ok. destruct (Nat.eq_dec n 0); [subst;apply Nat.divide_0_r|].
  destruct (twos n ltac:(lia)) as [v [r e]]. rewrite e.
  destruct (Nat.le_gt_cases t v).
  - apply Nat.divide_mul_l. now apply big_dvd.
  - assert (a:one (INR (2*r+1))) by
      (exists (INR r);split;[apply nat_in|rewrite plus_INR,mult_INR;cbn;ring]).
    exfalso. apply (lower t v _ (prod_one _ _ a one_) ltac:(lia)).
    rewrite e,mult_INR,Rmult_assoc in ok. exact ok.
Qed.

Lemma gap t k n m x y : (2<=t)%nat -> S k=width t ->
 S n=(width t*x)%nat -> S m=(width t*y)%nat ->
 candidate t x -> candidate t y -> hit n k -> hit m k ->
 related x y -> (y<=x)%nat ->
 Nat.divide (power (2*k)) (power (3*t+1)*(x-y)).
Proof.
  intros hi size a b cx cy nx ny par le.
  pose proof (scaled_sub _ _ _ (full t k n x size a cx nx) (full t k m y size b cy ny)) as s.
  destruct (calibration _ _ _ hi par) as [z [w e]].
  apply (from_Z _ _ z w). rewrite mult_INR,minus_INR by lia.
  rewrite <-Rmult_minus_distr_l,e in s.
  replace (3*t+1)%nat with ((t+2)+(S t+t-2))%nat by lia.
  fold (U (t+2+(S t+t-2))). rewrite times.
  rewrite !Rmult_assoc. rewrite !Rmult_assoc in s. exact s.
Qed.


Open Scope nat_scope.
Lemma small_address x : candidate 2 x -> Nat.divide x 210.
Proof.
  intros [pos d]. assert (l:common 7=420) by (vm_compute;reflexivity).
  change (Nat.divide (8*x) (4*common 7)) in d. rewrite l in d.
  apply (proj1 (Nat.mul_divide_cancel_l x 210 8 ltac:(lia))). exact d.
Qed.
Lemma seven x y : candidate 2 x -> candidate 2 y -> y<=x ->
 Nat.divide (power (2*7)) (power (3*2+1)*(x-y)) -> x=y.
Proof.
  intros a b le d.
  replace (2*7) with ((3*2+1)+7) in d by lia. rewrite pp in d.
  apply (proj1 (Nat.mul_divide_cancel_l _ _ (power (3*2+1)) ltac:(pose proof (p_pos (3*2+1));lia))) in d.
  change (Nat.divide 128 (x-y)) in d.
  pose proof (small_address _ a) as u. pose proof (small_address _ b) as v.
  pose proof (Nat.divide_pos_le x 210 ltac:(lia) u).
  destruct a as [p _]. destruct b as [q _]. destruct d as [j eq].
  destruct (Nat.eq_dec x y);[assumption|].
  assert (cut:x=y+128) by lia.
  destruct u as [w w1]. assert (w=1) by nia.
  assert (e:y=82) by nia. subst y. destruct v as [z z1]. lia.
Qed.

Lemma at_most t k x y : 2<=t -> S k=width t -> candidate t x -> candidate t y ->
 y<=x -> Nat.divide (power (2*k)) (power (3*t+1)*(x-y)) -> x=y.
Proof.
  intros high w a b le d.
  destruct (Nat.eq_dec t 2) as [eq|ne].
  - subst t. change (S k=8) in w. replace k with 7 in d by lia. now apply seven.
  - destruct (Nat.eq_dec x y); [assumption|].
    pose proof (below x t ltac:(lia) a) as bound. rewrite <- w in bound.
    replace (S k-1) with k in bound by lia.
    assert (nz:0<power (3*t+1)*(x-y)) by (apply Nat.mul_pos_pos;[apply p_pos|lia]).
    pose proof (Nat.divide_pos_le _ _ nz d).
    pose proof (Nat.mul_le_mono_l _ _ (power (3*t+1)) (Nat.le_sub_l x y)). lia.
Qed.

Lemma unique t k n m x y : 2<=t -> S k=width t ->
 S n=width t*x -> S m=width t*y ->
 candidate t x -> candidate t y -> hit n k -> hit m k ->
 related x y -> x=y.
Proof.
  intros high shape a b cx cy nx ny par.
  destruct (Nat.le_ge_cases y x).
  - apply (at_most t k x y high shape cx cy H). exact (gap t k n m x y high shape a b cx cy nx ny par H).
  - assert (rev:related y x) by (unfold related;rewrite Nat.add_comm;assumption).
    symmetry. apply (at_most t k y x high shape cy cx H).
    exact (gap t k m n y x high shape b a cy cx ny nx rev H).
Qed.

Lemma fourth k : 5<=k -> (exists m,k=2*m+1) -> forall n, hit n k -> Nat.divide (S n) (4*common k).
Proof.
  intros lim [m e] n yes. rewrite Nat.mul_comm,e.
  apply RowScale.limit;[lia|intro;apply Nat.divide_refl|now rewrite <-e].
Qed.

Lemma edge_case n k : 5<=k -> (exists m,k=2*m+1) -> hit n k ->
 ~Nat.divide (S n) (common k) -> exists t, 2<=t /\ S k=width t.
Proof.
  intros lim [m odd_] yes miss.
  destruct (twos (S k) ltac:(lia)) as [t [v eq]].
  assert (pure:S k=power t).
  { destruct (Nat.eq_dec (S k) (power t)); [assumption|]. exfalso.
    apply miss. rewrite odd_.
    rewrite <-(Nat.mul_1_r (common (2*m+1))).
    apply RowScale.limit; [lia| |now rewrite <-odd_].
    intros [d h]. rewrite <-odd_ in h.
    assert (div: Nat.divide (2*v+1) (power d)).
    { exists (power t). lia. }
    pose proof (Nat.gcd_greatest _ _ _ (Nat.divide_refl _) div) as g.
    rewrite odd_coprime in g. apply Nat.divide_1_r in g. nia. }
  destruct t; [change (S k=1) in pure;lia|].
  exists t. split; [|exact pure].
  destruct (Nat.le_gt_cases 2 t) as [big|small]; [assumption|].
  pose proof (mono (S t) 2 ltac:(lia)) as bound. change (power (S t)<=4) in bound. lia.
Qed.

Lemma candidate_of n k t :
 5<=k -> (exists m,k=2*m+1) -> S k=width t -> hit n k ->
 ~Nat.divide (S n) (common k) -> exists x,S n=width t*x /\ candidate t x.
Proof.
  intros hi odd_ shape found miss.
  destruct (twos (S n) ltac:(lia)) as [v [r de]].
  assert (large:k<power v).
  { destruct (Nat.lt_ge_cases k (power v));[assumption|]. exfalso. apply miss.
    destruct odd_ as [m eq]. destruct found as [_ [b pw]].
    pose proof (clear n m (common k) ltac:(rewrite eq;intros;now apply all_divide)) as a.
    rewrite <-eq,pw,Nat.mul_comm in a.
    rewrite de,Nat.mul_comm. apply together;[apply odd_coprime| |apply all_divide;split;auto using p_pos].
    apply (Nat.gauss _ (power b)); [|apply odd_coprime].
    eapply Nat.divide_trans; [|exact a]. rewrite de. apply Nat.divide_factor_r. }
  assert (e:S t<=v).
  { destruct (Nat.le_gt_cases (S t) v); [assumption|].
    pose proof (mono (S v) (S t) ltac:(lia)). rewrite (du v) in H0.
    unfold width in shape. pose proof (p_pos v);lia. }
  assert (d:Nat.divide (width t) (S n)) by (rewrite de;apply Nat.divide_mul_l;now apply big_dvd).
  destruct d as [x eq]. rewrite Nat.mul_comm in eq. exists x. split;[assumption|].
  split; [nia|]. replace (width t-1) with k by lia. rewrite <-eq.
  exact (fourth k hi odd_ n found).
Qed.

Lemma odd_only n k t x : 5<=k -> 2<=t -> S k=width t -> S n=width t*x ->
 candidate t x -> hit n k -> n<>2*k+1 -> exists v, x=2*v+1.
Proof.
  intros hi grow shape address cand good later.
  destruct (universal _ _ cand) as [v [od|ev]];[now exists v|].
  exfalso. apply later.
  assert (odd_ : exists m,k=2*m+1).
  { exists (power t-1). unfold width in shape. rewrite du in shape. lia. }
  assert (mid : S (2*k+1)=width t*2) by lia.
  assert (two:candidate t 2).
  { split;[lia|]. replace (width t-1) with k by lia. rewrite <-mid.
    apply fourth; [assumption|assumption|apply halfway]. }
  assert (par:related x 2) by (exists (2*v+2);lia).
  pose proof (unique t k n (2*k+1) x 2 grow shape address mid cand two good (halfway _) par).
  nia.
Qed.


Definition outside k n := hit n k /\ n<>2*k+1 /\ ~Nat.divide (S n) (common k).

Lemma unique_outside k n m : 5<=k -> (exists v,k=2*v+1) -> outside k n -> outside k m -> n=m.
Proof.
  intros lo odd_ [a [na ma]] [b [nb mb]].
  destruct (edge_case n k lo odd_ a ma) as [t [big shape]].
  destruct (candidate_of n k t lo odd_ shape a ma) as [x [u cx]].
  destruct (candidate_of m k t lo odd_ shape b mb) as [y [v cy]].
  destruct (odd_only n k t x lo big shape u cx a na) as [r first].
  destruct (odd_only m k t y lo big shape v cy b nb) as [s second].
  assert (pair:related x y) by (exists (r+s+1);lia).
  pose proof (unique t k n m x y big shape u v cx cy a b pair). congruence.
Qed.

Lemma later k n : 5<=k -> (exists v,k=2*v+1) ->
 hit n k -> n<>2*k+1 -> Nat.divide (S n) (common k * 2).
Proof.
  intros lo odd_ a na. destruct (Nat.eq_dec (common k mod S n) 0) as [yes|no].
  - apply Nat.divide_mul_l. apply D.test0;auto;lia.
  - assert (ma:~Nat.divide (S n) (common k)) by (intro bad;apply no; apply D.test0;assumption||lia).
    destruct (edge_case n k lo odd_ a ma) as [t [big shape]].
    destruct (candidate_of n k t lo odd_ shape a ma) as [x [u cx]].
    destruct (odd_only n k t x lo big shape u cx a na) as [r first].
    assert (l: 0<power t<=k).
    { unfold width in shape. rewrite du in shape. pose proof (p_pos t);lia. }
    destruct (all_divide k (power t) l) as [w price].
    pose proof (fourth _ lo odd_ n a) as order.
    unfold width in u. rewrite du in u.
    rewrite u,price in order |- *.
    replace (4*(w*power t)) with (2*power t*(2*w)) in order by ring.
    apply (proj1 (Nat.mul_divide_cancel_l x (2*w) (2*power t) ltac:(lia))) in order.
    assert (d:Nat.divide x w).
    { apply (Nat.gauss x 2 w order). rewrite first. exact (odd_coprime 1 r). }
    replace (w*power t*2) with (2*power t*w) by ring. now apply Nat.mul_divide_mono_l.
Qed.
