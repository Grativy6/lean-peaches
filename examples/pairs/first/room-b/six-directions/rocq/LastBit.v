From Stdlib Require Import Arith ZArith List Bool Lia.
Require Import SixBinary.
Require SixSimple.
Import ListNotations.
Open Scope Z_scope.

Definition base := [720;444;304;-75;55;-9;1].
Fixpoint poly (cs:list Z) (x:Z) : Z :=
  match cs with []=>0 | a::s=>a+x*poly s x end.
Definition F x := poly base x.
Lemma source x : F x=SixSimple.family 6 x.
Proof.
  rewrite SixSimple.reduction.
  unfold F,base,g,SixSimple.tweak. cbn [poly]. ring.
Qed.
Lemma diff cs x y : exists b,poly cs x-poly cs y=(x-y)*b.
Proof.
  induction cs as [|a s [b eq]].
  - exists 0. cbn;ring.
  - exists (poly s x+y*b). cbn [poly].
    replace ((x-y)*(poly s x+y*b)) with
      ((x-y)*poly s x+y*((x-y)*b)) by ring.
    rewrite <-eq. ring.
Qed.
Lemma move n x y (e:(price n|x-y)) (h:(price n|F y)) : (price n|F x).
Proof.
  destruct (diff base x y) as [u q],e as [v r],h as [w t]. unfold F in *.
  exists (v*u+w). replace ((v*u+w)*price n) with (v*price n*u+w*price n) by ring.
  rewrite <-r,<-t,<-q. ring.
Qed.

Definition labels := [3;4;5;6;10;13].
Definition member c := In c labels.
Definition config (c:Z) : Z * list Z :=
  if c=?3 then (128,[45;499;5536;40320;225280;1179648;4194304]) else
  if c=?4 then (128,[90;997;11056;82560;471040;1966080;4194304]) else
  if c=?5 then (512,[45;499;5554;40800;209920;688128;1048576]) else
  if c=?6 then (256,[180;1990;21668;148800;665600;1769472;2097152]) else
  if c=?10 then (256,[2385;22126;182108;840000;2263040;3342336;2097152]) else
  if c=?13 then (512,[5760;43630;283834;1008480;2053120;2260992;1048576]) else
  (1,[]).
Definition weight (c:Z) := fst (config c).
Definition normed c x := hd 0 (snd (config c)) + x + 2*x*poly (tl (snd (config c))) x.
Ltac branches h :=
  unfold member,labels in h; cbn [In] in h;
  repeat match goal with | H:_ \/ _ |- _ =>destruct H as [<-|H] end;try contradiction.

Lemma facts c (inC:member c) :
    0<=c<32 /\ 0<weight c /\ (weight c|512).
Proof.
  branches inC.
  all: vm_compute;split;[split;first [reflexivity|discriminate]|split;[reflexivity|]].
  all: first [exists 1;reflexivity|exists 2;reflexivity|exists 4;reflexivity].
Qed.

Lemma expands c t (inC:member c) :
    F (c+32*t)=weight c*normed c t.
Proof.
  branches inC;unfold F,base,normed,weight,config;cbn [Z.eqb Pos.eqb fst snd hd tl poly];ring.
Qed.

Lemma unit c x y : exists u, normed c x-normed c y=(x-y)*(1+2*u).
Proof.
  unfold normed. destruct (diff (tl (snd (config c))) x y) as [u h].
  set (s:=tl (snd (config c))) in *. exists (poly s x+y*u).
  replace ((x-y)*(1+2*(poly s x+y*u))) with
    (x-y+2*(x-y)*poly s x+2*y*((x-y)*u)) by ring.
  rewrite <-h. ring.
Qed.

Lemma same_input c n x y (one:(price n|normed c x)) (two:(price n|normed c y)) :
    (price n|x-y).
Proof.
  destruct (unit c x y) as [r e]. apply (cancel n _ r).
  rewrite <-e. apply Z.divide_sub_r;auto.
Qed.

Fixpoint pick c n :=
  match n with
  | O=>0
  | S t=>let y:=pick c t in y+(normed c y/price t mod 2)*price t
  end.

Lemma stage c n : 0<=pick c n<price n /\ (price n|normed c (pick c n)).
Proof.
  induction n as [|n [bound [a eq]]].
  - rewrite first. split;[change (0<=0<1);lia|apply Z.divide_1_l].
  - cbn [pick]. pose proof (positive n).
    assert (div:normed c (pick c n)/price n=a) by (rewrite eq,Z.div_mul by lia;reflexivity).
    rewrite div,next.
    pose proof (Z.div_mod a 2 ltac:(lia)). pose proof (Z.mod_pos_bound a 2 ltac:(lia)).
    split;[nia|].
    set (x:=pick c n+a mod 2*price n).
    destruct (unit c x (pick c n)) as [u h].
    exists (a/2 + a mod 2*(1+u)).
    replace (x-pick c n) with (a mod 2*price n) in * by (unfold x;lia). nia.
Qed.
Definition legal (p:Z->Z) (z:nat->Z) := forall n,
  0<=z n<price n /\ (price n|p (z n)) /\ (price n|z (S n)-z n).
Definition approx c n := c+32*pick c n.
Definition track c n := approx c n mod price n.

Lemma discard n x : (price n|x-x mod price n).
Proof. exists (x/price n). pose proof (positive n).
  pose proof (Z.div_mod x (price n) ltac:(lia)). nia.
Qed.

Lemma low_base n c : (price n|approx c n-track c n).
Proof. apply discard. Qed.

Lemma stays c (m:member c) : legal F (track c).
Proof.
  intro n. pose proof (positive n) as pos. split.
  - unfold track. apply Z.mod_pos_bound. assumption.
  - split.
    + eapply move with (y:=approx c n).
      * destruct (low_base n c) as [u h]. exists (-u). nia.
      * unfold approx. rewrite expands by assumption.
        destruct (proj2 (stage c n)) as [u eq].
        exists (weight c * u). rewrite eq;ring.
    + destruct (low_base n c) as [u a],(low_base (S n) c) as [v b].
      rewrite next in b. unfold approx in a,b. cbn [pick] in b.
      exists (u-2*v+32*(normed c (pick c n)/price n mod 2)). nia.
Qed.

Lemma low_high p z i j (le:(i<=j)%nat) (ok:legal p z) : (price i|z j-z i).
Proof.
  induction le as [|j le ih].
  - rewrite Z.sub_diag. apply Z.divide_0_r.
  - destruct (proj2 (proj2 (ok j))) as [u e].
    assert (r:(price i|price j)).
    { exists (price (j-i)%nat). unfold price. rewrite <-Z.pow_add_r by lia.
      f_equal;lia. }
    destruct r as [v f],ih as [w q]. exists (u*v+w).
    replace ((u*v+w)*price i) with (u*(v*price i)+w*price i) by ring.
    rewrite <-q,<-f,<-e;ring.
Qed.

Lemma read_low p z i j (le:(i<=j)%nat) (ok:legal p z) : z j mod price i=z i.
Proof.
  destruct (low_high _ _ _ _ le ok) as [t eq].
  replace (z j) with (z i+t*price i) by lia.
  rewrite Z.mod_add by (pose proof (positive i);lia).
  apply Z.mod_small. apply ok.
Qed.

Definition tag (u:nat) := negb (F (Z.of_nat u) mod 512 =? 0) ||
    existsb (Z.eqb (Z.of_nat u mod 32)) labels.
Lemma table : forallb tag (seq 0 512)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma label z (ok:legal F z) : member (z 5%nat).
Proof.
  destruct (ok 9%nat) as [range [root _]].
  change (0<=z 9%nat<512) in range. change (512|F (z 9%nat)) in root.
  assert (m:In (Z.to_nat (z 9%nat)) (seq 0 512)) by (apply in_seq;lia).
  pose proof (proj1 (forallb_forall _ _) table _ m) as h.
  unfold tag in h. rewrite Z2Nat.id in h by lia.
  rewrite (proj2 (Z.mod_divide (F (z 9%nat)) 512 ltac:(lia)) root),Z.eqb_refl in h.
  change (existsb (Z.eqb (z 9%nat mod price 5)) labels=true) in h.
  rewrite (read_low F z 5%nat 9%nat ltac:(lia) ok) in h.
  apply existsb_exists in h. destruct h as [x [l p]].
  apply Z.eqb_eq in p. rewrite p. exact l.
Qed.

Lemma head5 c (m:member c) : track c 5%nat=c.
Proof.
  destruct (facts _ m) as [bound _].
  unfold track,approx. change (price 5) with 32.
  rewrite (Z.mul_comm 32),Z.mod_add by lia. apply Z.mod_small;assumption.
Qed.

Lemma same_path z (ok:legal F z) n : z n=track (z 5%nat) n.
Proof.
  set (c:=z 5%nat). pose proof (label _ ok) as tag. fold c in tag.
  destruct (facts _ tag) as [small [pos [s eq]]].
  set (j:=(n+9)%nat).
  assert (scale:price j=512*price n).
  { unfold j,price. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. rewrite Z.mul_comm;reflexivity. }
  destruct (low_high F z 5%nat j ltac:(unfold j;lia) ok) as [t u].
  fold c in u. change (price 5) with 32 in u.
  assert (rep:z j=c+32*t) by lia.
  destruct (proj1 (proj2 (ok j))) as [r paid].
  rewrite rep,expands,scale in paid by assumption.
  assert (high:(price n|normed c t)).
  { exists (r*s). apply Z.mul_reg_l with (p:=weight c);[lia|].
    rewrite paid. replace (weight c*(r*s*price n)) with (r*(s*weight c*price n)) by ring.
    rewrite <-eq;ring. }
  destruct (same_input c n _ _ high (proj2 (stage c n))) as [k same].
  destruct (low_high F z n j ltac:(unfold j;lia) ok) as [l h].
  destruct (low_base n c) as [a q]. unfold approx in q.
  apply (equal_digit _ _ _ (proj1 (ok n)) (proj1 (stays _ tag n))).
  exists (32*k-l+a). nia.
Qed.

Theorem census :
    NoDup labels /\ length labels=6%nat /\
    (forall c,member c->legal F (track c) /\ track c 5%nat=c) /\
    (forall z,legal F z->exists c,member c /\ forall n,z n=track c n).
Proof.
  split.
  - unfold labels. repeat constructor;cbn;intuition discriminate.
  - split;[reflexivity|split].
    + intros c m;split;[apply stays|apply head5];assumption.
    + intros z h. exists (z 5%nat). split;[apply label|apply same_path];assumption.
Qed.

Lemma nine z (ok:legal F z) : In (z 9%nat) [163;68;293;390;106;13].
Proof.
  destruct (proj2 (proj2 (proj2 census)) z ok) as [c [m rep]].
  rewrite rep. branches m.
  all:vm_compute;intuition (try reflexivity).
Qed.
Lemma single w (ok:legal g w) : forall n,w n=point n.
Proof.
  destruct unique as [z [_ only]].
  intro n. rewrite (only w ok n),(only point through n). reflexivity.
Qed.

Definition visible d := exists z w,legal F z /\ legal g w /\ z d=w d.
Theorem overlap d : visible d <-> (d<=8)%nat.
Proof.
  split.
  - intros [z [w [left [right eq]]]].
    destruct (le_dec d 8);[assumption|].
    pose proof (read_low F z 9%nat d ltac:(lia) left) as a.
    rewrite eq, (read_low g w 9%nat d ltac:(lia) right), (single _ right) in a.
    pose proof (nine _ left) as h. rewrite <-a in h. vm_compute in h. intuition discriminate.
  - intro small.
    assert (m:member 10) by (unfold member,labels;cbn;auto 8).
    pose proof (stays _ m) as l.
    exists (track 10),point. split;[assumption|]. split;[exact through|].
    rewrite <-(read_low F (track 10) d 8%nat small l),
      <-(read_low g point d 8%nat small through).
    vm_compute. reflexivity.
Qed.
