(* Collision for 3k/2 binary factors on a monic relation of degree k.
   Keep all real size bins, omit one binary order, then minimize that
   order in the chosen group. *)
From Stdlib Require Import List Arith ZArith Lia.
Require Import LiftBits WordRows LocalSamples Denominators IntegerForms Canonical53
  Partners ProductWords Samples53 FiniteBoxes RatioCodes.
Import ListNotations.
Open Scope nat_scope.

Lemma choose_size d b h :
  exists m:nat,0<m /\ (b*m)^d*h < m^(S d).
Proof.
  set (m:=b^d*h+1). exists m. assert (p:0<m) by (unfold m;lia).
  split;[exact p|]. rewrite Nat.pow_mul_l,Nat.pow_succ_r'.
  replace (b^d*m^d*h) with ((b^d*h)*m^d) by ring.
  apply Nat.mul_lt_mono_pos_r;[pose proof (Nat.pow_nonzero m d ltac:(lia));lia|unfold m;lia].
Qed.
Lemma halves (x y u v:list nat) (eq:x++y=u++v) (len:length x=length u) :
  x=u /\ y=v.
Proof.
  revert u eq len. induction x as [|a x ih];intros [|b u] e h;cbn in *;try discriminate;[auto|].
  injection e as p t. destruct (ih _ t ltac:(lia));subst;auto.
Qed.

Definition key (k n:nat) z p (code:vec->list nat) xs :=
   local_code k z (input p n (digit xs)) ++ code (digit xs).
Lemma key_eq k n z p code x y (e:key k n z p code x=key k n z p code y) :
    local_code k z (input p n (digit x))=local_code k z (input p n (digit y)) /\
    code (digit x)=code (digit y).
Proof.
  unfold key in e. apply (halves _ _ _ _ e).
  unfold local_code. now rewrite !length_map.
Qed.

Theorem count f k n r (size:length f=S k) (slots:n=S (k+r))
    (binary_points:points f (length f)) (real_bound:arch_bound f n r) :
    collision f n.
Proof.
  intros p all.
  assert (pos:0<length f) by lia.
  destruct (bounded _ _ _ pos all) as [c price].
  destruct (real_bound p all) as [b [u [positive arch]]].
  set (limit:=box (length f) (span (length f) u)).
  set (width:=c+b+1).
  destruct (choose_size (k+r) width (length limit)) as [m [big cap]].
  destruct (arch m big) as [code [tag save]].
  set (h:=(Z.of_nat (c*m)+1)%Z).
  destruct (binary_points h ltac:(unfold h;lia)) as [z [sep roots]].
  assert (pay:forall xs,In xs (box n m) -> exists v d,
           pair f (input p n (digit xs)) v d /\ (d<h)%Z).
  { intros xs ok. destruct (price m _ (fit _ _ _ ok)) as [v [d [ticket le]]].
    exists v,d;split;[exact ticket|unfold h;lia]. }
  assert (tally:forall xs,In xs (box n m) -> forall i,i<length f ->
           val (input p n (digit xs)) (z i)<>0%Z /\
           depth (val (input p n (digit xs)) (z i))<=c*m).
  { intros xs ok i lt. destruct (pay _ ok) as [v [d [low up]]].
    destruct (at_level _ _ _ _ _ _ pos low up (roots _ lt)) as [nz [e _]].
    unfold h in up. split;[exact nz|lia]. }
  assert (range:forall xs, In xs (box n m) ->
      In (key k n z p code xs) (box (k+r) (width*m))).
  { intros xs inc. destruct (tag _ (fit _ _ _ inc)) as [bits small].
    apply member. unfold key,local_code,within. split.
    - rewrite length_app,length_map,length_seq. lia.
    - intros j seen. apply in_app_iff in seen. unfold width.
      destruct seen as [given|given].
      + apply in_map_iff in given. destruct given as [a [<- e]]. apply in_seq in e.
        pose proof (proj2 (tally _ inc a ltac:(lia)));nia.
      + specialize (small j given);nia. }
  assert (large:length (box (k+r) (width*m))*length limit < length (box n m)).
  { rewrite !volume,slots. exact cap. }
  destruct (many _ _ _ _ _ range large) as [group [id [huge [nodup block]]]].
  specialize (nodup (distinct n m)).
  destruct (anchor _ (fun xs=>last_order z (input p n (digit xs))) group ltac:(lia))
    as [lead [leader win]].
  destruct (block _ leader) as [old fixed].
  destruct (pay _ old) as [v [d [partner high]]].
  set (value:=fun xs:list nat=>red f (mulp (input p n (digit xs)) v)).
  assert (enough:forall xs, In xs group -> room (length f) u d (value xs)).
  { intros xs incl. destruct (block _ incl) as [whole eq]. rewrite <-fixed in eq.
    destruct (key_eq _ _ _ _ _ _ _ eq) as [local real].
    pose proof (save _ _ (fit _ _ _ whole) (fit _ _ _ old) real v d partner) as bounded.
    split;[apply length_red,pos|]. intros a m0. split;[exact (bounded _ m0)|].
    apply (coefficient_bound _ z h _ _ _ (input p n (digit xs)) pos sep roots partner high).
    - intros i test. rewrite size in test. apply portion with (n:=k);[symmetry;exact local|apply win,incl|exact test].
    - intros i test. exact (proj1 (tally _ whole i test)).
    - exact m0. }
  assert (range2:forall xs,In xs group ->
     In (map (encode (length f) u d) (value xs)) limit).
  { intros xs inc. apply fits_in;[exact (proj1 partner)|exact (enough _ inc)]. }
  destruct (twice _ _ _ _ range2 nodup huge) as [x [y [ax [ay [diff eq]]]]].
  pose proof (proj1 (block _ ax)) as left. pose proof (proj1 (block _ ay)) as right.
  pose proof (legal _ _ _ (fit _ _ _ left)) as vx.
  pose proof (legal _ _ _ (fit _ _ _ right)) as vy.
  exists (digit x),(digit y). split;[exact vx|]. split;[exact vy|]. split.
  - intro identical. apply diff. exact (injective _ _ _ _ left right identical).
  - apply (remove_partner _ _ _ pos _ _ _ _ _ vx vy partner).
    exact (list_equal _ _ _ _ _ (proj1 partner) (proj2 (enough _ ax)) (proj2 (enough _ ay)) eq).
Qed.
