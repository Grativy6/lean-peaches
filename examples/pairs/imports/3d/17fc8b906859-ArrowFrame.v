From Stdlib Require Import Reals Psatz ZArith Ring.
Require Import ArrowRadicals.
Open Scope R_scope.

Record space := pt { px:R; py:R; pz:R }.
Definition add a b := pt (px a+px b) (py a+py b) (pz a+pz b).
Definition mul t a := pt (t*px a) (t*py a) (t*pz a).
Definition sub a b := add a (mul (-1) b).
Definition dot a b := px a*px b+py a*py b+pz a*pz b.
Definition norm a := px a^2+py a^2+pz a^2.
Definition zero := pt 0 0 0.
Definition horizontal a := px a+py a+pz a=0.
Definition other a b := mul (-1) (add a b).

Definition target := 360+72*sqrt 5.
Definition u := 3-3*sqrt 5+3*sqrt 2.
Definition v0 := 6+2*sqrt 5-2*sqrt 2.
Definition w := 3+sqrt 5-sqrt 2.
Definition left t := target-3*t^2.
Definition frame a b := horizontal a /\ horizontal b /\
  norm a=left u /\ norm b=left v0 /\ norm (other a b)=left w.
Lemma lengths :
    left u=144+126*sqrt 5-54*sqrt 2+54*sqrt 5*sqrt 2 /\
    left v0=168+72*sqrt 2+24*sqrt 5*sqrt 2 /\
    left w=312+54*sqrt 5+18*sqrt 2+6*sqrt 5*sqrt 2.
Proof.
  unfold left,target,u,v0,w.
  pose proof rad5. pose proof rad2. repeat split;nra.
Qed.
Lemma limits :
    500<left u<530 /\ 320<left v0<370 /\ 455<left w<500.
Proof.
  pose proof rad5. pose proof rad2. pose proof (sqrt_pos 5). pose proof (sqrt_pos 2).
  assert (223/100<sqrt 5<224/100) by (split;nra).
  assert (141/100<sqrt 2<142/100) by (split;nra).
  assert (0<u<1) by (unfold u;lra).
  assert (15/2<v0<8) by (unfold v0;lra).
  assert (3<w<4) by (unfold w;lra).
  assert (520<target<522) by (unfold target;lra).
  unfold left. repeat split;nra.
Qed.

Lemma triangle a b c : 0<a -> (c-a-b)^2<4*a*b ->
  exists A B,horizontal A /\ horizontal B /\
    norm A=a /\ norm B=b /\ norm (other A B)=c.
Proof.
  intros P T. set (t:=sqrt (a/2)).
  assert (V:0<t) by (unfold t;apply sqrt_lt_R0;lra).
  assert (H:t*t=a/2) by (unfold t;apply sqrt_def;lra).
  set (s:=(c-a-b)/(4*t)).
  assert (D:4*t*s=c-a-b) by (unfold s;field;lra).
  assert (E:0<b-2*s*s).
  { apply (Rmult_lt_reg_l (4*a));[lra|]. rewrite <-D in T.
    replace ((4*t*s)^2) with (16*(t*t)*s*s) in T by ring. rewrite H in T. lra. }
  set (r:=sqrt ((b-2*s*s)/6)).
  assert (K:r*r=(b-2*s*s)/6) by (unfold r;apply sqrt_def;lra).
  exists (pt t (-t) 0),(pt (s+r) (-s+r) (-2*r)).
  unfold horizontal,norm,other,add,mul;cbn [px py pz]. repeat split;lra.
Qed.
Theorem realized : exists A B,frame A B.
Proof.
  destruct limits as [X [Y Z0]]. apply triangle;[lra|].
  assert (-445<left w-left u-left v0<0) by lra.
  nra.
Qed.

Definition turn A B (i j:R) := add (mul i A) (mul j B).
Lemma plane A B i j : frame A B -> horizontal (turn A B i j).
Proof.
  intros [P [Q _]]. unfold turn,add,mul,horizontal in *;cbn [px py pz].
  replace (px A) with (-py A-pz A) by lra. replace (px B) with (-py B-pz B) by lra. ring.
Qed.
Lemma rule A B i j : norm (turn A B i j) =
  (i^2-i*j)*norm A+(j^2-i*j)*norm B+i*j*norm (other A B).
Proof. unfold norm,turn,other,add,mul. cbn [px py pz];ring. Qed.
Theorem gram A B i j : frame A B ->
   norm (turn A B i j)=144*i^2+168*j^2+(126*i^2-72*i*j)*sqrt 5+
       (-54*i^2+72*j^2)*sqrt 2+6*(3*i-2*j)^2*sqrt 5*sqrt 2.
Proof.
  intros [_ [_ [X [Y Z0]]]]. destruct lengths as [H [K L]].
  rewrite rule,X,Y,Z0,H,K,L. ring.
Qed.
