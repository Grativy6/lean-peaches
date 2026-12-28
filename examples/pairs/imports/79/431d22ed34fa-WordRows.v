(* Integer products at ordinary arguments, using the supplied 25-power tags. *)
From Stdlib Require Import Arith ZArith Lia.
Require Import LiftBits.
Open Scope Z_scope.

Definition vec := nat -> Z.
Fixpoint sum (n:nat) (f:vec) : Z :=
  match n with O=>0 | S k=>sum k f + f k end.
Fixpoint prod (n:nat) (f:vec) : Z :=
  match n with O=>1 | S k=>prod k f * f k end.
Definition valid n (x:vec) := forall i, (i<n)%nat -> 0<=x i.
Definition dot n (v x:vec) := sum n (fun i=>v i*x i).
Definition word n (g x:vec) := prod n (fun i=>g i^x i).
Definition square (f:vec) : vec := fun i=>(f i)^2.
Definition half (x:vec) : vec := fun i=>x i/2.
Definition low (x:vec) : vec := fun i=>x i mod 2.
Definition matches n (x y:vec) := forall i, (i<n)%nat -> x i=y i.
Definition line p z v e := 0<=v /\ 0<=e /\
  exists u,u mod 2=1 /\ z=2^v*u /\ same (p+3) (u^2) (25^e).
Definition seen n p (z v e:vec) := forall i,(i<n)%nat -> line p (z i) (v i) (e i).
Definition units n p (u e:vec) := forall i,(i<n)%nat ->
   u i mod 2=1 /\ same (p+3) ((u i)^2) (25^(e i)).
Definition linked n p v e x y :=
  valid n v /\ valid n e /\ dot n v x=dot n v y /\
  forall t,0<=t -> exists u,units n p u e /\ same t (word n (square u) x) (word n (square u) y).
Definition coincide n p v e x y :=
  forall t,0<=t -> exists z,seen n p z v e /\ same t (word n z x) (word n z y).

Lemma sum_eq n f g (h:matches n f g) : sum n f=sum n g.
Proof. induction n;[reflexivity|]. cbn [sum]. rewrite IHn;[rewrite h by lia;reflexivity|intros i m;apply h;lia]. Qed.
Lemma sum_add n (f g:vec) : sum n (fun i=>f i+g i)=sum n f + sum n g.
Proof. induction n;cbn [sum];[ring|rewrite IHn;ring]. Qed.
Lemma sum_scale n (f:vec) c : sum n (fun i=>c*f i)=c*sum n f.
Proof. induction n;cbn [sum];[ring|rewrite IHn;ring]. Qed.
Lemma sum_le n (f g:vec) (h:forall i,(i<n)%nat->f i<=g i) : sum n f<=sum n g.
Proof. induction n;cbn [sum];[lia|]. apply Z.add_le_mono;[apply IHn;intros;apply h|apply h];lia. Qed.
Lemma sum_ge n f (h:valid n f) : 0<=sum n f.
Proof.
  induction n;cbn [sum];[lia|].
  pose proof (h n ltac:(lia)). assert (valid n f) by (intros i m;apply h;lia).
  specialize (IHn H0);lia.
Qed.
Lemma dot_ge n v x (a:valid n v) (b:valid n x) : 0<=dot n v x.
Proof. apply sum_ge. intros i m. apply Z.mul_nonneg_nonneg;auto. Qed.
Lemma dot_same n v x y (h:matches n x y) : dot n v x=dot n v y.
Proof. apply sum_eq. intros i m. now rewrite (h _ m). Qed.
Lemma dot_split n v x : dot n v x=2*dot n v (half x)+dot n v (low x).
Proof.
  unfold dot,half,low. rewrite <-sum_scale,<-sum_add.
  apply sum_eq. intros i m. pose proof (Z.div_mod (x i) 2 ltac:(lia)). nia.
Qed.
Lemma sum_same n p (f g:vec) (h:forall i,(i<n)%nat -> same p (f i) (g i)) :
    same p (sum n f) (sum n g).
Proof.
  induction n;cbn [sum];[apply refl|]. apply plus;[apply IHn;intros;apply h|apply h];lia.
Qed.
Lemma prod_eq n f g (h:matches n f g) : prod n f=prod n g.
Proof. induction n;[reflexivity|]. cbn [prod]. rewrite IHn;[rewrite h by lia;reflexivity|intros i m;apply h;lia]. Qed.
Lemma prod_pair n (f g:vec) : prod n (fun i=>f i*g i)=prod n f * prod n g.
Proof. induction n;cbn [prod];[ring|rewrite IHn;ring]. Qed.
Lemma prod_same n p (f g:vec) (h:forall i,(i<n)%nat -> same p (f i) (g i)) :
    same p (prod n f) (prod n g).
Proof.
  induction n;cbn [prod];[apply refl|]. apply mul;[apply IHn;intros;apply h|apply h];lia.
Qed.
Lemma collect n (f:vec) a (ok:valid n f) : prod n (fun i=>a^f i)=a^sum n f.
Proof.
  induction n;cbn [prod sum];[reflexivity|].
  assert (valid n f) by (intros i m;apply ok;lia).
  rewrite IHn by assumption. rewrite Z.pow_add_r;[reflexivity|apply sum_ge;assumption|apply ok;lia].
Qed.
Lemma word_square n g x : word n (square g) x=(word n g x)^2.
Proof.
  unfold word,square. induction n;cbn [prod];[reflexivity|].
  rewrite IHn. rewrite Z.pow_mul_l. replace (g n^2) with (g n*g n) by ring.
  rewrite Z.pow_mul_l. ring.
Qed.
Lemma word_same n z x y (h:matches n x y) : word n z x=word n z y.
Proof. apply prod_eq. intros i m. now rewrite (h _ m). Qed.
Lemma word_split n z x (good:valid n x) :
    word n z x=(word n z (half x))^2*word n z (low x).
Proof.
  rewrite <-word_square. unfold word,square,half,low. rewrite <-prod_pair.
  apply prod_eq. intros i m. pose proof (good _ m).
  pose proof (Z.div_mod (x i) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (x i) 2 ltac:(lia)).
  rewrite <-Z.pow_mul_r by lia. rewrite <-Z.pow_add_r by lia. now rewrite <-H0.
Qed.

Lemma extract n p z v e (h:seen n p z v e) :
    valid n v /\ valid n e /\ exists u,units n p u e /\
       forall i,(i<n)%nat->z i=2^v i*u i.
Proof.
  split;[intros i m;exact (proj1 (h _ m))|].
  split;[intros i m;exact (proj1 (proj2 (h _ m)))|].
  exists (fun i=>z i / 2^v i).
  assert (one:forall i,(i<n)%nat -> forall w,z i=2^v i*w -> z i/2^v i=w).
  { intros i m w eq. pose proof (proj1 (h _ m)).
    rewrite eq,Z.mul_comm,Z.div_mul;[reflexivity|].
    pose proof (Z.pow_pos_nonneg 2 (v i) ltac:(lia) H);lia. }
  split;intros i m;destruct (h _ m) as [_ [_ [w [odd [eq r]]]]];rewrite (one i m w eq);auto.
Qed.

Lemma word_at n (z v u x:vec) (ok:valid n v) (ex:valid n x)
    (f:forall i,(i<n)%nat->z i=2^v i*u i) :
    word n z x=2^dot n v x*word n u x.
Proof.
  unfold dot,word. rewrite <-collect.
  - rewrite <-prod_pair. apply prod_eq;intros i m. rewrite (f _ m),Z.pow_mul_l,Z.pow_mul_r;
      [reflexivity|apply ok,m|apply ex,m].
  - intros i m. apply Z.mul_nonneg_nonneg;auto.
Qed.

Lemma unit_odd n p u e x (h:units n p u e) (ex:valid n x) : (word n u x) mod 2=1.
Proof.
  assert (ag:same 1 (word n u x) (prod n (fun _=>1))).
  { apply prod_same. intros i m.
    replace 1 with (1^x i) at 2 by (rewrite Z.pow_1_l by (apply ex,m);reflexivity).
    apply power;[apply mod_iff;[lia|exact (proj1 (h _ m))]|apply ex,m]. }
  assert (all:forall j,prod j (fun _=>1)=1) by (intro j;induction j;cbn [prod];[reflexivity|rewrite IHj;ring]).
  rewrite all in ag. apply mod_iff in ag;[exact ag|lia].
Qed.

Lemma same_order a b t x y (lo:0<=a) (hi:a<t) (cmp:b<t)
    (left:x mod 2=1) (h:same t (2^a*x) (2^b*y)) : b<=a.
Proof.
  destruct (Z_le_gt_dec b a);[assumption|].
  pose proof (lower (a+1) t _ _ ltac:(lia) h) as u.
  assert (d:(2^(a+1)|2^b*y)).
  { replace b with ((a+1)+(b-(a+1))) by lia. rewrite (Z.pow_add_r 2 (a+1)) by lia.
    rewrite <-Z.mul_assoc. apply Z.divide_factor_l. }
  assert (w:(2^(a+1)|2^a*x)).
  { replace (2^a*x) with ((2^a*x-2^b*y)+2^b*y) by ring. apply Z.divide_add_r;assumption. }
  rewrite Z.pow_add_r in w by lia.
  apply Z.mul_divide_cancel_l in w;[|pose proof (Z.pow_pos_nonneg 2 a ltac:(lia) lo);lia].
  change (2|x) in w. apply Z.mod_divide in w;lia.
Qed.

Theorem from_points n p v e x y (a:valid n x) (b:valid n y) (co:coincide n p v e x y) :
   linked n p v e x y.
Proof.
  destruct (co 0 ltac:(lia)) as [s [at0 _]].
  destruct (extract _ _ _ _ _ at0) as [pv [pe _]].
  pose proof (dot_ge _ _ _ pv a) as dx. pose proof (dot_ge _ _ _ pv b) as dy.
  assert (equal:dot n v x=dot n v y).
  { set (k:=dot n v x+dot n v y+1).
    destruct (co k ltac:(unfold k;lia)) as [z [ok eq]].
    destruct (extract _ _ _ _ _ ok) as [_ [_ [u [h f]]]].
    rewrite (word_at _ _ _ _ _ pv a f),(word_at _ _ _ _ _ pv b f) in eq.
    apply Z.le_antisymm.
    - apply (same_order _ (dot n v x) k _ _ dy ltac:(unfold k;lia) ltac:(unfold k;lia)
         (unit_odd _ _ _ _ _ h b) (rev _ _ _ eq)).
    - apply (same_order _ (dot n v y) k _ _ dx ltac:(unfold k;lia) ltac:(unfold k;lia)
         (unit_odd _ _ _ _ _ h a) eq). }
  split;[exact pv|]. split;[exact pe|]. split;[exact equal|].
  intros t pos. destruct (co (dot n v x+t) ltac:(lia)) as [z [ok eq]].
  destruct (extract _ _ _ _ _ ok) as [_ [_ [u [h f]]]].
  exists u. split;[assumption|].
  rewrite (word_at _ _ _ _ _ pv a f),(word_at _ _ _ _ _ pv b f),<-equal in eq.
  apply scale in eq;try lia.
  rewrite !word_square. apply power;[exact eq|lia].
Qed.

Lemma signature n p u e x (tags:units n p u e) (ev:valid n e) (ok:valid n x) :
    same (p+3) (word n (square u) x) (25^dot n e x).
Proof.
  unfold dot. rewrite <-collect.
  - apply prod_same. intros i m. rewrite Z.pow_mul_r by auto.
    apply power;[apply (proj2 (tags _ m))|auto].
  - intros i m. apply Z.mul_nonneg_nonneg;auto.
Qed.

Theorem same_signal n p v e x y (pos:0<=p)
    (a:valid n x) (b:valid n y) (rel:linked n p v e x y) :
    dot n v x=dot n v y /\ same p (dot n e x) (dot n e y).
Proof.
  destruct rel as [pv [pe [eq both]]]. split;[assumption|].
  destruct (both (p+3) ltac:(lia)) as [u [tags agree]].
  apply compare_tags;[lia|exact (dot_ge _ _ _ pe a)|exact (dot_ge _ _ _ pe b)|].
  eapply chain;[apply rev;exact (signature _ _ _ _ _ tags pe a)|].
  eapply chain;[exact agree|exact (signature _ _ _ _ _ tags pe b)].
Qed.

Lemma half_ok n x (h:valid n x) : valid n (half x).
Proof. intros i m. apply Z.div_pos;[apply h|];lia. Qed.
Lemma low_ok n x : valid n (low x).
Proof. intros i m. unfold low. pose proof (Z.mod_pos_bound (x i) 2 ltac:(lia));lia. Qed.
Lemma quarter_word n p u e x (h:units n p u e) (good:valid n x) :
    word n (square u) x mod 4=1.
Proof.
  rewrite word_square. pose proof (unit_odd _ _ _ _ _ h good).
  pose proof (Z.div_mod (word n u x) 2 ltac:(lia)).
  set (s:=word n u x) in *.
  replace (s^2) with (1+(s/2*(s/2+1))*4) by nia. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma descend n p v e x y (a:valid n x) (b:valid n y) (rel:linked n p v e x y)
    (identical:matches n (low x) (low y)) : linked n p v e (half x) (half y).
Proof.
  destruct rel as [pv [pe [eq obs]]].
  split;[assumption|]. split;[assumption|]. split.
  - rewrite (dot_split n v x),(dot_split n v y),(dot_same _ _ _ _ identical) in eq. lia.
  - intros t pos. destruct (obs (t+1) ltac:(lia)) as [u [good h]].
    exists u. split;[exact good|].
    rewrite (word_split _ _ _ a),(word_split _ _ _ b),(word_same _ _ _ _ identical) in h.
    pose proof (quarter_word n p u e (low y) good (low_ok n y)) as mod4.
    assert (odd:word n (square u) (low y) mod 2=1).
    { pose proof (Z.div_mod (word n (square u) (low y)) 4 ltac:(lia)).
      replace (word n (square u) (low y)) with
        (1+(2*(word n (square u) (low y)/4))*2) at 1 by lia.
      rewrite Z.mod_add by lia;reflexivity. }
    apply unsquare;[exact pos| | |].
    + apply (quarter_word n p u e _ good),half_ok,a.
    + apply (quarter_word n p u e _ good),half_ok,b.
    + exact (cancel (t+1) _ _ _ ltac:(lia) odd h).
Qed.

Definition matrix := nat->vec.
Definition recoverable (n r:nat) (p:Z) (v e:matrix) :=
  forall x y:vec, valid n x -> valid n y ->
    (forall i,(i<r)%nat->dot n (v i) x=dot n (v i) y /\ same p (dot n (e i) x) (dot n (e i) y)) ->
    matches n (low x) (low y).

Lemma recover_below n r p v e (pos:0<=p) (back:recoverable n r p v e) :
  forall h, 0<=h -> forall x y, valid n x -> valid n y ->
  (forall i,(i<n)%nat -> x i<=h /\ y i<=h) ->
  (forall j,(j<r)%nat -> linked n p (v j) (e j) x y) -> matches n x y.
Proof.
  apply (ind0 (fun h=>forall x y, valid n x -> valid n y ->
    (forall i,(i<n)%nat -> x i<=h /\ y i<=h) ->
    (forall j,(j<r)%nat -> linked n p (v j) (e j) x y) -> matches n x y)).
  - intros x y a b bounds _ i m. pose proof (a _ m). pose proof (b _ m).
    specialize (bounds _ m);lia.
  - intros h ph ih x y a b bounds all.
    assert (bit:matches n (low x) (low y)).
    { apply back;[assumption|assumption|]. intros j m.
      exact (same_signal _ _ _ _ _ _ pos a b (all _ m)). }
    assert (next:matches n (half x) (half y)).
    { apply ih;[apply half_ok,a|apply half_ok,b| |].
      - intros i m. specialize (bounds _ m). unfold half.
        pose proof (Z.div_mod (x i) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (x i) 2 ltac:(lia)).
        pose proof (Z.div_mod (y i) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (y i) 2 ltac:(lia)). lia.
      - intros j m. exact (descend _ _ _ _ _ _ a b (all _ m) bit). }
    intros i m. specialize (bit _ m). specialize (next _ m). unfold low in bit. unfold half in next.
    pose proof (Z.div_mod (x i) 2 ltac:(lia)). pose proof (Z.div_mod (y i) 2 ltac:(lia)). lia.
Qed.

Lemma bound_vec n (x:vec) : exists t,0<=t /\ forall i,(i<n)%nat -> x i<=t.
Proof.
  induction n as [|n [t [p bound]]].
  - exists 0;split;[lia|intros;lia].
  - exists (Z.max (x n) t). split;[lia|]. intros i m.
    destruct (Nat.eq_dec i n) as [->|no];[lia|]. specialize (bound i ltac:(lia)). lia.
Qed.

Theorem faithful n r p v e (pos:0<=p) (back:recoverable n r p v e)
    (x y:vec) (a:valid n x) (b:valid n y)
    (all:forall i,(i<r)%nat->coincide n p (v i) (e i) x y) : matches n x y.
Proof.
  destruct (bound_vec n x) as [h [l u]]. destruct (bound_vec n y) as [k [m w]].
  apply (recover_below _ _ _ _ _ pos back (h+k) ltac:(lia));[assumption|assumption| |].
  - intros i t. specialize (u _ t). specialize (w _ t);lia.
  - intros i t. apply from_points;auto.
Qed.
