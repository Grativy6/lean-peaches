From Stdlib Require Import Reals ZArith Psatz List Arith Ring.
Require Import ArrowRadicals ArrowFrame ArrowLabels.
Import ListNotations.
Require Import ArrowCode ArrowAliases.
Open Scope R_scope.

Definition diagonal s := pt s s s.
Lemma slope A s (h:horizontal A) (l:norm A=left s) :
  norm (mul (1/12) (add (diagonal s) A))=target/144.
Proof.
  replace (norm (mul (1/12) (add (diagonal s) A)))
    with ((norm A+3*s^2+2*s*(px A+py A+pz A))/144)
    by (unfold norm,mul,add,diagonal;cbn [px py pz];field).
  unfold horizontal in h;rewrite l,h. unfold left;field.
Qed.
Lemma opposite A s (l:norm A=left s) : norm A=left (-s).
Proof. rewrite l;unfold left;ring. Qed.

Lemma every A B (F:frame A B) :
    forall t,In t arrows -> norm (actual A B t)=target/144.
Proof.
  destruct F as [h [k [U [V W]]]].
  assert (l:horizontal (other A B)) by
    (unfold horizontal,other,add,mul in *;cbn [px py pz];lra).
  intros t L. cbn [arrows In] in L.
  destruct L as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]].
  1-6: unfold norm,target;open_coords;ring_simplify;pose proof rad5;lra.
  - rewrite <- (slope A u h U). f_equal;apply ext;unfold diagonal,u;open_coords;ring.
  - rewrite <- (slope A (-u) h (opposite A u U)). f_equal;apply ext;unfold diagonal,u;open_coords;ring.
  - rewrite <- (slope B v0 k V). f_equal;apply ext;unfold diagonal,v0;open_coords;ring.
  - rewrite <- (slope B (-v0) k (opposite B v0 V)). f_equal;apply ext;unfold diagonal,v0;open_coords;ring.
  - rewrite <- (slope _ w l W). f_equal;apply ext;unfold diagonal,other,w;open_coords;ring.
  - rewrite <- (slope _ (-w) l (opposite _ w W)).
    f_equal;apply ext;unfold diagonal,other,w;open_coords;ring.
Qed.

Definition corner m := diff (code (bit m)) center.
Lemma stable m (h:In m masks) : ha (corner m)=0%Z /\ hb (corner m)=0%Z.
Proof.
  assert (T:forallb (fun i => andb (Z.eqb (ha (corner i)) 0) (Z.eqb (hb (corner i)) 0))
       masks=true) by (vm_compute;reflexivity).
  apply forallb_forall with (x:=m) in T;[|easy].
  rewrite Bool.andb_true_iff,!Z.eqb_eq in T;easy.
Qed.

Lemma centered A B m (hm:In m masks) :
    sub (chosen A B m) (actual A B center)=mul (1/12) (plain (corner m)).
Proof.
  rewrite <-selection,<-actual_diff. fold (corner m).
  destruct (stable m hm) as [i j].
  unfold actual,openMark. rewrite i,j. apply ext;unfold turn,add,mul;cbn [px py pz];ring.
Qed.
Theorem all_corners_real : exists A B,
    (forall t,In t arrows -> norm (actual A B t)=target/144) /\
    (forall m,In m masks -> (0<m)%nat /\ (m<4096)%nat /\
     sub (chosen A B m) (actual A B center)=mul (1/12) (plain (corner m))).
Proof.
  destruct realized as [A [B F]]. exists A,B;split;[apply every;easy|].
  intros m hm. destruct (listed m hm) as [x [y _]].
  split;[exact x|split;[lia|apply centered;easy]].
Qed.

Local Open Scope nat_scope.
Local Open Scope bool_scope.

Lemma different A B m n (F:frame A B) (hm:In m masks) (hn:In n masks) :
    chosen A B m=chosen A B n <-> m=n.
Proof.
  destruct (listed m hm) as [_ [a [b c]]].
  destruct (listed n hn) as [_ [d _]].
  rewrite (coincide A B m n F ltac:(lia) ltac:(lia));unfold aliases;lia.
Qed.

Lemma register : length masks=50 /\ NoDup masks /\ length arrows=12 /\ (0<target/144)%R.
Proof.
  assert (T:nodup Nat.eq_dec masks=masks) by (vm_compute;reflexivity).
  split;[easy|split;[rewrite <-T;apply NoDup_nodup|split;[easy|]]].
  unfold target;pose proof (sqrt_pos 5);lra.
Qed.

Lemma response A B m i (F:frame A B) (hm:In m masks) (hi:i<13) :
    available A B [i] m <-> Nat.testbit m i=false.
Proof.
  rewrite (survives _ _ _ _ F hm). split.
  - intro H. destruct (lt_dec i 12) as [u|u];[apply H;[left;easy|exact u]|].
    assert (T:forallb (fun n=>negb (Nat.testbit n 12)) masks=true) by (vm_compute;easy).
    apply forallb_forall with (x:=m) in T;[|exact hm].
    replace i with 12 by lia. apply Bool.negb_true_iff;easy.
  - intros K j [<-|[]] _;easy.
Qed.

Definition absent n i j := Nat.testbit n i || Nat.testbit n j.
Lemma two A B m i j (F:frame A B) (hm:In m masks) (u:i<12) (v:j<12) :
    available A B [i;j] m <-> absent m i j=false.
Proof.
  rewrite (survives _ _ _ _ F hm). unfold absent;rewrite Bool.orb_false_iff;split.
  - intro H;split;apply H;cbn [In];auto.
  - intros [K L] k [<-|[<-|[]]] _;easy.
Qed.
Theorem blind A B m (F:frame A B) (hm:In m masks) :
    (available A B [6;7] m <-> available A B [8;9] m) /\
    (available A B [6;7] m <-> available A B [10;11] m).
Proof.
  assert (T:forallb (fun n=>Bool.eqb (absent n 6 7) (absent n 8 9) &&
      Bool.eqb (absent n 6 7) (absent n 10 11)) masks=true) by (vm_compute;easy).
  apply forallb_forall with (x:=m) in T;[|easy].
  rewrite Bool.andb_true_iff,!Bool.eqb_true_iff in T. destruct T as [K L].
  rewrite !(two _ _ m _ _ F hm) by lia. rewrite <-K,<-L;tauto.
Qed.
