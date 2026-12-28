(* Common desk for the full k+1 strip and the two-entry color strip.
   Each child is obtained by retaining one parity of its expanded parent. *)
From Stdlib Require Import Arith PeanoNat Lia List Bool.
Require Import TestStrip.
Require RowScale.
Import ListNotations.
Open Scope nat_scope.

Definition tag := (nat*bool)%type.
Definition sheet := nat->tag.
Definition sample k : sheet := fun n=>(zeros k n,powerFlag k n).
Definition check k (f:sheet) d r :=
   existsb (fun j=>negb (Nat.eqb (fst (f (r+2^d*(S j)))) (fst (f r)))) (seq 0 k).
Definition split d (rs:list nat) := rs++map (fun r=>r+2^d) rs.
Fixpoint walk k f d :=
  match d with O=>[0] | S j=>filter (check k f (S j)) (split j (walk k f j)) end.
Definition active k d := walk k (sample k) d.

Definition added k d r := map (fun i=>r+2^d*((k+1)+i)) (seq 0 (k+1)).
Definition batch k d rs := flat_map (added k d) rs.
Fixpoint request k f d : list nat :=
  match d with
  | O=>seq 0 (k+1)
  | S j=>request k f j++batch k j (walk k f j)
  end.
Definition ledger k d := request k (sample k) d.
Definition seen k (f:sheet) d n :=
   exists j r, j<=d /\ In r (walk k f j) /\ n=r+2^j.
Definition read k f d n := k<n /\ seen k f d n /\ snd (f n)=true.

Lemma p_pos n : 0<2^n.
Proof. pose proof (Nat.pow_nonzero 2 n ltac:(lia));lia. Qed.
Lemma lift_mod p x y : x<p -> (x+p*y) mod p=x.
Proof. intro L. rewrite Nat.mul_comm,Nat.Div0.mod_add;now apply Nat.mod_small. Qed.
Lemma split_iff d rs : (forall x,In x rs->x<2^d) -> forall n,
   In n (split d rs) <-> n<2^S d /\ In (n mod 2^d) rs.
Proof.
  intros L n. unfold split. rewrite in_app_iff,in_map_iff,Nat.pow_succ_r by lia.
  split.
  - intros [I|[x [<- I]]];pose proof (L _ I) as B.
    + rewrite Nat.mod_small by lia. easy || (split;[lia|easy]).
    + replace (x+2^d) with (x+2^d*1) at 2 by lia. rewrite lift_mod by lia. split;[lia|easy].
  - intros [N I]. destruct (lt_dec n (2^d)).
    + left. now rewrite Nat.mod_small in I by lia.
    + right. exists (n mod 2^d). split;[|exact I].
      replace n with (n-2^d+2^d*1) at 1 by lia. rewrite lift_mod by lia. lia.
Qed.

Lemma mapped (f:nat->nat) xs :
   (forall a b,f a=f b->a=b) -> NoDup xs -> NoDup (map f xs).
Proof.
  intros F N. induction N;cbn [map];constructor;auto.
  intro I. apply in_map_iff in I. destruct I as [b [V T]]. apply F in V;subst;easy.
Qed.
Lemma narrow_walk k f d :
  NoDup (walk k f d) /\ forall r,In r (walk k f d) -> r<2^d.
Proof.
  induction d.
  - cbn [walk]. split;[constructor;[easy|constructor]|intros r [<-|H];[cbn;lia|easy]].
  - cbn [walk]. destruct IHd as [N L]. split.
    + apply NoDup_filter. unfold split. apply NoDup_app;[easy|apply mapped;[intros;lia|easy]|].
      intros i I J. rewrite in_map_iff in J. destruct J as [x [<- X]]. specialize (L _ I);lia.
    + intros r I. apply filter_In in I. destruct I as [I _];apply (split_iff d _ L) in I;tauto.
Qed.

Lemma active_spec k d : 0<k -> forall r,In r (active k d) <-> mixed k d r.
Proof.
  intros K. induction d;intro r.
  - split.
    + intros [<-|I];[|easy]. pose proof (carries k 0 _ K (RowScale.halfway k) ltac:(cbn;lia)) as H.
      now rewrite Nat.mod_1_r in H.
    + intros [x [y [E _]]]. rewrite Nat.mod_1_r in E. now left.
  - unfold active. cbn [walk]. rewrite filter_In.
    rewrite (split_iff d _ (proj2 (narrow_walk _ _ _))).
    split.
    + intros [[L _] T]. apply open_iff;[exact L|exact T].
    + intro H. assert (R:r<2^S d).
      { destruct H as [x [y [A _]]]. rewrite <-A. apply Nat.mod_upper_bound,Nat.pow_nonzero;lia. }
      split;[split;[easy|apply IHd;now apply down]|]. exact (proj2 (open_iff _ _ _ R) H).
Qed.
Lemma narrow k d : 0<k -> length (active k d)<=k.
Proof.
  intro K. eapply mixed_bound with (k:=k) (d:=d).
  - apply narrow_walk.
  - intros. now apply active_spec.
Qed.

Lemma batch_at k d rs n :
  In n (batch k d rs) <->
  exists r i, In r rs /\ i<=k /\ n=r+2^d*(k+1+i).
Proof.
  unfold batch. rewrite in_flat_map.
  split.
  - intros [r [R H]]. unfold added in H. rewrite in_map_iff in H.
    destruct H as [i [E I]]. apply in_seq in I. exists r,i. split;[easy|split;[lia|auto]].
  - intros [r [i [R [I ->]]]]. exists r. split;[easy|].
    apply in_map_iff. exists i. split;[easy|apply in_seq;lia].
Qed.
Lemma batch_band k d f n : In n (batch k d (walk k f d)) ->
    2^d*(k+1)<=n<2^S d*(k+1).
Proof.
  rewrite batch_at,Nat.pow_succ_r by lia. intros [r [i [R [I ->]]]].
  pose proof (proj2 (narrow_walk _ _ _) _ R). nia.
Qed.
Lemma batch_once k d rs : NoDup rs -> (forall r,In r rs->r<2^d) ->
    NoDup (batch k d rs).
Proof.
  intros N. induction N as [|x rs N T I];intro L;[constructor|].
  change (NoDup (added k d x ++ batch k d rs)).
  apply NoDup_app.
  - apply mapped;[intros i j E;pose proof (p_pos d);nia|apply seq_NoDup].
  - apply I. intros;apply L;now right.
  - intros n M H. apply batch_at in H. destruct H as [r [i [R [B E]]]].
    apply in_map_iff in M. destruct M as [j [F J]].
    assert (D:x=r).
    { replace r with (n mod 2^d) at 1.
      - rewrite <-F. symmetry. apply lift_mod,L;now left.
      - rewrite E. apply lift_mod,L;now right. }
    subst;contradiction.
Qed.

Theorem once k f d :
  NoDup (request k f d) /\ forall n,In n (request k f d)->n<2^d*(k+1).
Proof.
  induction d.
  - cbn [request]. split;[apply seq_NoDup|]. intros n T. apply in_seq in T;cbn;lia.
  - cbn [request]. destruct IHd as [N I]. split.
    + apply NoDup_app;[easy|apply batch_once;apply narrow_walk|].
      intros n A B. specialize (I n A). apply batch_band in B;lia.
    + intros n T. apply in_app_iff in T. destruct T as [A|A].
      * apply I in A. rewrite Nat.pow_succ_r by lia;nia.
      * apply batch_band in A;lia.
Qed.

Lemma extend_strip k d f r :
   (forall x, In x (walk k f d) -> forall i,i<=k -> In (x+2^d*i) (request k f d)) ->
   In r (split d (walk k f d)) ->
   forall i,i<=k -> In (r+2^S d*i) (request k f (S d)).
Proof.
  intros issue R. intros i I. assert (T:exists b j, In b (walk k f d) /\ j<=2*k+1 /\ r+2^S d*i=b+2^d*j).
  { rewrite Nat.pow_succ_r by lia. apply in_app_iff in R. destruct R as [Q|Q].
    + exists r,(2*i). split;[easy|split;[lia|ring]].
    + apply in_map_iff in Q. destruct Q as [x [<- X]].
      exists x,(1+2*i). split;[easy|split;[lia|ring]]. }
  destruct T as [b [j [J [B E]]]]. rewrite E. cbn [request]. apply in_app_iff.
  destruct (le_dec j k) as [H|H].
  - left. now apply issue.
  - right. apply batch_at. exists b,(j-(k+1)). split;[exact J|].
    split;[lia|]. now replace (k+1+(j-(k+1))) with j by lia.
Qed.

Lemma issue k d f r : In r (walk k f d) ->
   forall i,i<=k -> In (r+2^d*i) (request k f d).
Proof.
  revert r. induction d;intros r R i I.
  - destruct R as [<-|R];[apply in_seq;cbn;lia|easy].
  - apply filter_In in R. eapply extend_strip;[exact IHd|exact (proj1 R)|exact I].
Qed.

Lemma child_strip k d f r : In r (split d (walk k f d)) ->
   forall i,i<=k -> In (r+2^S d*i) (request k f (S d)).
Proof. apply extend_strip. exact (issue k d f). Qed.

Lemma retest k d r f g :
  (forall i,i<=k -> fst (f (r+2^d*i))=fst (g (r+2^d*i))) -> check k f d r=check k g d r.
Proof.
  intro A. pose proof (A 0 (Nat.le_0_l _)) as B. rewrite Nat.mul_0_r,Nat.add_0_r in B.
  unfold check. rewrite B. apply Bool.eq_true_iff_eq. rewrite !existsb_exists.
  split;intros [i [I J]];exists i;split;try easy.
  - apply in_seq in I. now rewrite A in J by lia.
  - apply in_seq in I. now rewrite A by lia.
Qed.

Definition labels k d (f g:sheet) :=
  forall n, In n (request k f d) -> fst (f n)=fst (g n).
Lemma prefix k f i d : i<=d -> incl (request k f i) (request k f d).
Proof.
  intro L. induction L;[apply incl_refl|]. intros n R. apply in_app_iff. left;auto.
Qed.
Lemma replay k d f g : labels k d f g ->
   walk k g d=walk k f d /\ request k g d=request k f d.
Proof.
  induction d;intro E;[easy|]. destruct IHd as [A B].
  { intros n N. apply E. apply in_app_iff. now left. }
  cbn [walk request]. rewrite A,B. split;[|easy].
  apply filter_ext_in. intros r R. symmetry. apply retest.
  intros i I. apply E. now apply child_strip.
Qed.

Lemma shape k d f g : labels k d f g -> forall n,seen k f d n <-> seen k g d n.
Proof.
  intros E n. unfold seen.
  assert (B:forall j,j<=d -> walk k g j=walk k f j).
  { intros j J. apply replay. intros i I. apply E. apply (prefix _ _ _ _ J). exact I. }
  split;intros [j [r [J [R X]]]];exists j,r;[rewrite B by lia|rewrite B in R by lia];auto.
Qed.
Lemma saved k d f n : 0<k -> seen k f d n -> In n (request k f d).
Proof.
  intros K [j [r [J [R ->]]]].
  apply (prefix _ _ _ _ J). replace (r+2^j) with (r+2^j*1) by lia.
  apply issue;easy || lia.
Qed.
Lemma read_saved k d f g :
  0<k -> (forall i,In i (request k f d) -> f i=g i) ->
    forall n, read k g d n <-> read k f d n.
Proof.
  intros K E n.
  assert (T:labels k d f g) by (intros i I;now rewrite E by easy).
  unfold read. rewrite <- (shape _ _ _ _ T).
  split;intros [L [P X]];split;[easy|split|easy|split];try easy;
    rewrite (E _ (saved _ _ _ _ K P)) in *;easy.
Qed.

Lemma original k d : 0<k -> forall n,
    (read k (sample k) d n <-> n<2^S d /\ RowScale.hit n k).
Proof.
  intros K n. unfold read. cbn [sample snd].
  rewrite flagged. split.
  - intros [L [[j [r [J [R ->]]]] P]]. split;[|now split].
    pose proof (proj2 (narrow_walk _ _ _) _ R).
    pose proof (Nat.pow_le_mono_r 2 j d ltac:(lia) J). rewrite Nat.pow_succ_r by lia. lia.
  - intros [L H]. pose proof (proj1 H) as G. split;[exact G|]. split;[|exact (proj2 H)].
    pose proof (Nat.log2_spec n ltac:(lia)) as [A B].
    assert (D:Nat.log2 n<=d) by (apply Nat.lt_succ_r;apply (proj1 (Nat.log2_lt_pow2 n (S d) ltac:(lia)));easy).
    set (j:=Nat.log2 n) in *. exists j,(n mod 2^j). split;[easy|].
    split;[apply (proj2 (active_spec k _ K _));now apply carries|].
    rewrite Nat.pow_succ_r in B by lia.
    replace n with (n-2^j+2^j*1) at 2 by lia. rewrite lift_mod by lia. lia.
Qed.

Lemma batch_size k d xs : length (batch k d xs)=(k+1)*length xs.
Proof.
  induction xs as [|x xs I];[cbn [batch flat_map length];lia|].
  change (length (added k d x++batch k d xs)=(k+1)*S(length xs)).
  rewrite length_app,I. unfold added. rewrite length_map,length_seq;lia.
Qed.
Lemma expense k f d :
  length (request k f (S d))=length (request k f d)+(k+1)*length (walk k f d).
Proof. cbn [request]. now rewrite length_app,batch_size. Qed.
Lemma bill k d : 0<k -> length (ledger k d)<=(k+1)*(k*d+1).
Proof.
  intro K. induction d.
  - unfold ledger. cbn [request]. rewrite length_seq. nia.
  - unfold ledger in *. rewrite expense. pose proof (narrow k d K). unfold active in H. nia.
Qed.

Definition uses k d n := k<n /\ seen k (sample k) d n.
Lemma exact_flags k d g : 0<k -> labels k d (sample k) g ->
   ((forall n,read k g d n <-> n<2^S d /\ RowScale.hit n k) <->
    forall n,uses k d n -> snd (g n)=snd (sample k n)).
Proof.
  intros K T. split.
  - intros H n [N S].
    specialize (H n). rewrite <-(original _ _ K n) in H. unfold read in H.
    rewrite <-(shape _ _ _ _ T n) in H. now apply Bool.eq_true_iff_eq;tauto.
  - intros H n. rewrite <-(original _ _ K n).
    unfold read. rewrite <-(shape _ _ _ _ T n). unfold uses in H.
    split;intros [N [S E]];specialize (H n (conj N S));split;[easy|split|easy|split];congruence.
Qed.
