From Stdlib Require Import Reals Lra Lia.
Require Import SixSamples Exchange.
Open Scope R_scope.
Local Abbreviation Point := (Pt R).
Local Abbreviation Curve := (Poly R).
Local Abbreviation atP := (SixSamples.atP R Rplus Rmult).
Local Abbreviation update := (SixSamples.update R Rplus Rmult).
Local Abbreviation poly := (SixSamples.poly R).
Local Abbreviation x := (SixSamples.x R).
Local Abbreviation y := (SixSamples.y R).
Local Abbreviation pt := (SixSamples.pt R).
Local Abbreviation xp := (SixSamples.xp R Rplus).
Local Abbreviation yp := (SixSamples.yp R Rplus).
Local Abbreviation xm := (SixSamples.xm R Rminus).
Local Abbreviation ym := (SixSamples.ym R Rminus).
Local Abbreviation diag := (SixSamples.diag R Rplus).
Local Abbreviation ax := (SixSamples.ax R 1 Rplus Rmult).
Local Abbreviation ay := (SixSamples.ay R 1 Rplus Rmult).

Local Abbreviation linear := (SixSamples.linear R Rplus Rmult).
Local Abbreviation lines := (SixSamples.lines R Rplus Rmult).



Definition Line := (R*(R*R))%type.

Definition touch (l : Line) (p : Point) := linear (fst l) (fst (snd l)) (snd (snd l)) p.
Definition live (l : Line) := fst l<>0 \/ fst (snd l)<>0.
Definition duo (l m : Line) := lines (fst l) (fst (snd l)) (snd (snd l)) (fst m) (fst (snd m)) (snd (snd m)).
Definition middle (p q : Point) : Point := ((x p+x q)/2,(y p+y q)/2).

Theorem line_law (p q:Point) : exists l:Line, live l /\ touch l p=0 /\ touch l q=0.
Proof.
  destruct (Req_dec (x p) (x q)) as [h|h].
  - exists (1,(0,-x p)). unfold live,touch,SixSamples.linear. cbn [fst snd]. split. left;lra. split;lra.
  - exists (y p-y q,(x q-x p,x p*y q-x q*y p)).
    unfold live,touch,SixSamples.linear. cbn [fst snd]. split. right;lra. split;ring.
Qed.

Theorem midpoint_law (l:Line) (p q:Point) :
    touch l (middle p q)=(touch l p+touch l q)/2.
Proof. unfold touch,middle,SixSamples.linear,SixSamples.x,SixSamples.y. cbn [fst snd]. field. Qed.

Theorem duo_law (l m:Line) (p:Point) : atP (duo l m) p=touch l p*touch m p.
Proof. unfold duo,touch. apply (lines_law R 0 1 Rplus Rmult Rminus Ropp RTheory). Qed.

Theorem product_law (l m:Line) (a:live l) (b:live m) : ~Vanishes (duo l m).
Proof.
  intros [u [v [w _]]]. unfold duo,SixSamples.lines,SixSamples.poly in u,v,w.
  cbn [xx xy yy] in u,v,w. unfold live in a,b.
  destruct (Req_dec (fst l) 0) as [k|k].
  - assert (nz:fst (snd l)<>0) by tauto.
    destruct (Rmult_integral _ _ w) as [e|d];try contradiction.
    rewrite k,Rmult_0_l,Rplus_0_l in v.
    destruct (Rmult_integral _ _ v);tauto.
  - destruct (Rmult_integral _ _ u) as [e|c];try contradiction.
    rewrite c,Rmult_0_r,Rplus_0_r in v. destruct (Rmult_integral _ _ v);tauto.
Qed.

Definition Pass (a b c d e:Point) :=
  exists q:Curve, ~Vanishes q /\ atP q a=0 /\ atP q b=0 /\ atP q c=0 /\ atP q d=0 /\ atP q e=0.

Theorem five_law (a b c d e:Point) : Pass a b c d e.
Proof.
  destruct (line_law a b) as [u [hu [ua ub]]].
  destruct (line_law c d) as [v [hv [vc vd]]].
  destruct (line_law a c) as [w [hw [wa wc]]].
  destruct (line_law b d) as [z [hz [zb zd]]].
  destruct (Req_dec (touch w b) 0) as [k|k].
  - destruct (line_law d e) as [m [hm [md me]]].
    exists (duo w m). split. apply product_law;assumption.
    rewrite !duo_law,wa,k,wc,md,me. repeat split;ring.
  - destruct (Req_dec (touch z a) 0) as [j|j].
    + destruct (line_law c e) as [m [hm [mc me]]].
      exists (duo z m). split. apply product_law;assumption.
      rewrite !duo_law,j,zb,zd,mc,me. repeat split;ring.
    + set (f:=duo u v). set (g:=duo w z).
      destruct (Req_dec (atP f e) 0) as [h|h].
      * exists f. split. exact (product_law _ _ hu hv).
        unfold f in *. rewrite duo_law in h. rewrite !duo_law,ua,ub,vc,vd. repeat split;try ring;assumption.
      * set (r:= -atP g e / atP f e). set (q:=update g f r).
        pose proof (update_law R 0 1 Rplus Rmult Rminus Ropp RTheory) as add.
        assert (e0:atP q e=0) by (unfold q;rewrite add;unfold r;field;auto).
        assert (nz:~Vanishes q).
        { intro bad. pose proof (zero_law _ bad (middle a b)) as hm. unfold q in hm.
          rewrite add in hm.
          assert (fe:atP f (middle a b)=0) by (unfold f;rewrite duo_law,midpoint_law,ua,ub;field).
          assert (we:touch w (middle a b)<>0) by (rewrite midpoint_law,wa;lra).
          assert (ze:touch z (middle a b)<>0) by (rewrite midpoint_law,zb;lra).
          rewrite fe,Rmult_0_r,Rplus_0_r in hm. unfold g in hm. rewrite duo_law in hm.
          destruct (Rmult_integral _ _ hm);contradiction. }
        exists q. split. exact nz. do 4 (split;[unfold q,g,f;rewrite add,!duo_law;
          repeat first [rewrite ua|rewrite ub|rewrite vc|rewrite vd|rewrite wa|rewrite wc|rewrite zb|rewrite zd];ring|]).
        exact e0.
Qed.
