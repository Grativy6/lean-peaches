(* Two exact shift rules. All polynomial arithmetic here is signed. *)
From Stdlib Require Import List ZArith Lia Bool PeanoNat Arith.
Require Import PolynomialRows SplitRows AffineRows OddSteps.
Import ListNotations.
Open Scope Z_scope.

Definition close d x y := (bits d|x-y).
Lemma same d x : close d x x.
Proof. unfold close;rewrite Z.sub_diag;apply Z.divide_0_r. Qed.
Lemma turn d x y : close d x y -> close d y x.
Proof. intro E. unfold close. replace (y-x) with (-(x-y)) by ring. apply Z.divide_opp_r;easy. Qed.
Lemma chain d x y z : close d x y -> close d y z -> close d x z.
Proof.
  intros A B. unfold close. replace (x-z) with ((x-y)+(y-z)) by ring.
  apply Z.divide_add_r;easy.
Qed.
Lemma reduce d e x y : (d<=e)%nat -> close e x y -> close d x y.
Proof. intros A B;exact (lower _ _ _ A B). Qed.
Lemma mod_eq d x y : close d x y <-> x mod bits d=y mod bits d.
Proof.
  split.
  - intros [v E]. symmetry. apply Z.mod_unique with (y/bits d+v);[left;apply Z.mod_pos_bound,positive|].
    pose proof (Z.div_mod y (bits d) (nonzero _));nia.
  - intro H. exists (x/bits d-y/bits d). rewrite !Z.mod_eq in H by apply nonzero;nia.
Qed.
Lemma point d x : close d x (x mod bits d).
Proof. apply mod_eq. rewrite Z.mod_mod by apply nonzero;easy. Qed.
Lemma shift d e x y a : close d x y <-> close (e+d) (a+bits e*x) (a+bits e*y).
Proof.
  unfold close. rewrite concat. split;intros [u E];exists u.
  - replace (a+bits e*x-(a+bits e*y)) with (bits e*(x-y)) by ring. rewrite E. ring.
  - apply (proj1 (Z.mul_cancel_l _ _ (bits e) (nonzero _)));nia.
Qed.
Lemma carry d (f:Z->Z) u : live_at d f -> forall x y,
  close (d+u) (f x) (f y) <-> close u x y.
Proof.
  intros [_ H] x y. destruct (H x y) as [v E].
  unfold close. rewrite E,concat. split.
  - intros [a A]. apply (discard _ v). exists a.
    apply (proj1 (Z.mul_cancel_l _ _ (bits d) (nonzero _))).
    rewrite Z.mul_assoc in A. nia.
  - intros [a A]. exists (a*(2*v+1)). rewrite A. ring.
Qed.

(* Start the lift as far along the row as desired. *)
Lemma lift d f : live_at d f -> forall u target start, (bits d | target) ->
  exists x,start<=x /\ close (d+u) (f x) target.
Proof.
  intro A. induction u;intros a N T.
  - exists N. rewrite Nat.add_0_r. split;[easy|apply Z.divide_sub_r;[apply full_live|];easy].
  - destruct (IHu a N T) as [x [X [v E]]].
    destruct (Z.eq_dec (v mod 2) 0) as [H|H].
    + apply Z.mod_divide in H as [c ->];[|lia]. exists x.
      rewrite Nat.add_succ_r. split;[easy|]. exists c. rewrite twice. nia.
    + pose proof (Z.mod_pos_bound v 2 ltac:(lia)). pose proof (Z.div_mod v 2 ltac:(lia)).
      destruct (proj2 A (x+bits u) x) as [z Z].
      replace v with (2*(v/2)+1) in E by lia.
      exists (x+bits u). split;[pose proof (positive u);lia|].
      exists (v/2+z+1). rewrite Nat.add_succ_r,twice,concat.
      rewrite concat in E. replace (f (x+bits u)-a) with ((f (x+bits u)-f x)+(f x-a)) by ring.
      rewrite Z,E. ring.
Qed.

Fixpoint expand (a b:Z) (q:list Z) : list Z :=
  match q with []=>[] | c::p =>
    let u:=expand a b p in add (c::multiple b u) (multiple a u)
  end.
Lemma expand_at a b q x : value (expand a b q) x=value q (a+b*x).
Proof.
  induction q;[easy|]. cbn [expand]. rewrite add_value. cbn [value].
  rewrite !multiple_value,IHq;ring.
Qed.

(* Coefficients of H in increasing powers of z=2n-17. *)
Definition fit := [-418087965763436544000;18225456418431959040;1247567136320126976;
  48618138752778240;1509473208238080;40193344143360;1066714267648;
  28689039360;99614720;0;1048576].
Definition word x := (value fit (2*x-17)-bits 27)/bits 28.
Definition obs L x := word x mod bits L.
Definition branch a := map (fun v=>v/bits 28)
  (add [-bits 27] (expand (2*a-17) 4 fit)).
Definition good h l :=
  match l with x::y::t=>(high h x && exact_bit h y && forallb (high (S h)) t)%bool | _=>false end.
Lemma proof h l : good h l=true -> live_at h (value l).
Proof.
  destruct l as [|x [|y t]];try discriminate. cbn [good].
  rewrite !Bool.andb_true_iff. intros [[X Y] T]. apply live_value;easy.
Qed.
Lemma verify_branch a : a=0 \/ a=1 ->
   multiple (bits 28) (branch a)=add [-bits 27] (expand (2*a-17) 4 fit) /\
   live_at 0 (value (branch a)).
Proof.
  intros [-> | ->];(split;[vm_compute;reflexivity|apply proof;vm_compute;reflexivity]).
Qed.
Lemma read_branch a : a=0 \/ a=1 -> forall x, word (a+2*x)=value (branch a) x.
Proof.
  intros K x. destruct (verify_branch _ K) as [V _].
  pose proof (multiple_value (bits 28) (branch a) x) as E.
  rewrite V,add_value,expand_at in E. assert (F : value [-bits 27] x= -bits 27) by (cbn [value];ring).
  rewrite F in E.
  unfold word. replace (2*(a+2*x)-17) with (2*a-17+4*x) by ring.
  replace (value fit (2*a-17+4*x)-bits 27) with (value (branch a) x * bits 28) by
    (rewrite (Z.mul_comm (value _ _)),<-E;ring). apply Z.div_mul,nonzero.
Qed.

Lemma same_side L x y : close 1 x y ->
  (obs L x=obs L y <-> close (S L) x y).
Proof.
  intro P. apply mod_eq in P.
  set (a:=y mod 2). assert (B:a=0 \/ a=1) by (unfold a;pose proof (Z.mod_pos_bound y 2 ltac:(lia));lia).
  assert (X:x=a+2*(x/2)).
  { change (x mod 2=a) in P. pose proof (Z.div_mod x 2 ltac:(lia));lia. }
  assert (Y:y=a+2*(y/2)) by (pose proof (Z.div_mod y 2 ltac:(lia));unfold a;lia).
  assert (H:forall i j,obs L (a+2*i)=obs L (a+2*j) <-> close (S L) (a+2*i) (a+2*j)).
  { intros i j. unfold obs. rewrite !(read_branch _ B),<-mod_eq.
    rewrite (carry 0 _ L (proj2 (verify_branch _ B))).
    exact (shift L 1 i j a). }
  specialize (H (x/2) (y/2)). now rewrite <-X,<-Y in H.
Qed.
Lemma congruent L x y : close (S L) x y -> obs L x=obs L y.
Proof.
  intro E. apply (same_side L x y (reduce 1 (S L) _ _ ltac:(lia) E));easy.
Qed.
Lemma crop L A x : (L<=A)%nat -> obs A x mod bits L=obs L x.
Proof.
  intro T. symmetry. apply mod_eq. apply (reduce _ _ _ _ T),point.
Qed.
Lemma shorter L A x y : (L<=A)%nat -> obs A x=obs A y -> obs L x=obs L y.
Proof.
  intro T. rewrite <-(crop _ A x T),<-(crop _ A y T). intros ->;easy.
Qed.
Lemma any L x w N : 0<=w<bits L ->
  exists z,N<=z /\ close 1 z x /\ obs L z=w.
Proof.
  intro W. set (a:=x mod 2). assert (A:a=0 \/ a=1) by
    (unfold a;pose proof (Z.mod_pos_bound x 2 ltac:(lia));lia).
  pose proof (proj2 (verify_branch _ A)) as C.
  destruct (lift _ _ C L w (Z.max N 0) (Z.divide_1_l w)) as [i [I D]].
  exists (a+2*i). split;[lia|]. split.
  - apply mod_eq. change ((a+2*i) mod 2=x mod 2). fold a.
    rewrite Z.mul_comm,Z_mod_plus_full,Z.mod_small;lia.
  - unfold obs. rewrite read_branch by exact A. apply mod_eq in D. change (value (branch a) i mod bits L=w mod bits L) in D.
    rewrite (Z.mod_small w _ W) in D;easy.
Qed.
