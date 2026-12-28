From Stdlib Require Import Reals Psatz.
Open Scope R_scope.

Record P:= point { x:R; y:R; z:R }.
Record Qd:= quad { a:R; b:R; c:R; d:R; e:R; f:R }.
Definition val (q:Qd) (p:P) :=
 a q*(x p)^2 + b q*(y p)^2 + c q*(z p)^2 + d q*x p*y p + e q*x p*z p + f q*y p*z p.
Definition A:=point (9/2) 0 0.
Definition B:=point (9/4) (9/4) 0.
Definition C:=point (18/5) 0 (9/5).
Definition D:=point 2 2 1.
Definition E:=point 4 1 (-1).
Definition W:=point 4 0 1.
Definition V:=point 0 0 9.
Definition O:=point (13/4) 1 (1/2).
Definition U:=point (19/5) (1/2) (2/5).
Definition plane p:=2*x p+2*y p+z p=9.
Definition H p:=2*((x p)^2+(y p)^2+(z p)^2)-x p*(2*x p+2*y p+z p).
Definition inside p:=plane p /\ H p<=0.
Definition near r u v:= -r<=u-v /\ u-v<=r.
Definition guard r q:=near r (val q A) 0 /\ near r (val q B) 0 /\ near r (val q C) 0 /\
 near r (val q D) 0 /\ near r (val q E) 0.
Definition Fits p delta w r:=exists read:R->R->R->R->R->R->R,
 forall q l m n o u s,
 near delta (val q A) l -> near delta (val q B) m -> near delta (val q C) n ->
 near delta (val q D) o -> near delta (val q E) u -> near w (val q p) s ->
 near r (val q V) (read l m n o u s).
Definition minus q:=quad (-a q) (-b q) (-c q) (-d q) (-e q) (-f q).
Definition adjust q k:=quad (a q) (b q+2*k) (c q+2*k) (d q-2*k) (e q-k) (f q).
Definition blank:=quad 0 0 0 0 0 0.
Definition unitQ:=quad (4/81) (4/81) (1/81) (8/81) (4/81) (4/81).
Definition plusQ:=quad (4/81) (188/405) (493/405) (-32/45) (-224/405) (68/81).
Definition minusQ:=quad (-4/81) (-52/405) (493/405) (-8/405) (-16/45) (52/81).
Definition edgeQ:= adjust unitQ (244/405).
Definition oldQ h w:=adjust (quad (4*h/81) (4*h/81) (h/81) (8*h/81) (4*h/81) (4*h/81)) ((h+w)/2).

Lemma opposite q p: val (minus q) p = -val q p.
Proof. unfold val,minus. cbn. ring. Qed.
Lemma update q p k : val (adjust q k) p=val q p+k*H p.
Proof. unfold val,adjust,H. cbn. ring. Qed.

Lemma bound p h w r (ok:Fits p h w r) q (g:guard h q) (endp:near w (val q p) 0) :
 val q V<=r.
Proof.
 assert (flip:forall t m, near m (val q t) 0->near m (val (minus q) t) 0).
 { intros t m. rewrite opposite. unfold near. intros [l u]. split;lra. }
 destruct ok as [read test]. destruct g as [i [j [k [l n]]]].
 pose proof(test q 0 0 0 0 0 0 i j k l n endp)as hi.
 pose proof(test (minus q) 0 0 0 0 0 0 (flip _ _ i) (flip _ _ j) (flip _ _ k)
    (flip _ _ l) (flip _ _ n) (flip _ _ endp))as lo.
 rewrite opposite in lo. unfold near in hi,lo. lra.
Qed.

Lemma fixedGuard h q (g:guard h q) k:guard h (adjust q k).
Proof.
 unfold guard. rewrite !update.
 assert (va:H A=0) by (unfold H,A;cbn;lra).
 assert (vb:H B=0) by (unfold H,B;cbn;lra).
 assert (vc:H C=0) by (unfold H,C;cbn;lra).
 assert (vd:H D=0) by (unfold H,D;cbn;lra).
 assert (ve:H E=0) by (unfold H,E;cbn;lra).
 rewrite va,vb,vc,vd,ve,Rmult_0_r,!Rplus_0_r. exact g.
Qed.

Lemma original q : val q V=32*val q A+50*val q C-81*val q W.
Proof. unfold val,V,A,C,W. cbn. field. Qed.
Lemma originalPrice h w r (pos:0<=h) (posw:0<=w):Fits W h w r <-> 82*h+81*w<=r.
Proof.
 split.
 - intro ok. assert (g:guard h (oldQ h w)).
   { unfold oldQ. apply fixedGuard. unfold guard,near,val,A,B,C,D,E. cbn. repeat split;lra. }
   assert (s:near w (val (oldQ h w) W) 0) by (unfold near,oldQ,adjust,val,W;cbn;split;lra).
   pose proof (bound _ _ _ _ ok _ g s) as t. unfold oldQ,adjust,val,V in t. cbn in t. lra.
 - intro cost. exists (fun l _ n _ _ s=>32*l+50*n-81*s).
   intros q l m n o u s i _ j _ _ k. rewrite original. unfold near in *. split;lra.
Qed.
Lemma bestRead q: val q V=
  -(64/5)*val q B+(33/2)*val q C+(27/2)*val q D+(99/5)*val q E-36*val q U.
Proof. unfold val,V,B,C,D,E,U. cbn. field. Qed.
Lemma works:Fits U 1 1 (493/5).
Proof.
 exists(fun _ m n o u s=> -(64/5)*m+(33/2)*n+(27/2)*o+(99/5)*u-36*s).
 intros q l m n o u s _ i j k a1 a2. rewrite bestRead. unfold near in *. split;lra.
Qed.
