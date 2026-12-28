From Stdlib Require Import Arith List Lia.
Require Play Sections.
Require Import Arrows Sheet Bounds Between Verdicts.

Inductive Tight (e:Graph)(h:Label)(i:nat):nat->Prop:=
 | base:Tight e h i i
 | step:forall x y p q, Tight e h i x->In(x,(y,(p,q)))e->
      h y+q=h x+p->Tight e h i y.

Theorem extract e i j p q h (ok:respects e h)(walk:Route e i j p q):
 h j+q=h i+p->Tight e h i j.
Proof.
 induction walk as[|x y a b u v prev ih edge];intro eq;[constructor|].
 pose proof(debit _ _ _ _ _ _ ok prev). specialize(ok _ _ _ _ edge).
 exact(step _ _ _ _ _ _ _ (ih ltac:(lia)) edge ltac:(lia)).
Qed.
Theorem transfer e i j g h (ok:respects e g)(walk:Tight e h i j):
 g j+h i<=g i+h j.
Proof.
 induction walk as[|x y u v prev ih edge eq];[lia|].
 specialize(ok _ _ _ _ edge);lia.
Qed.

Definition cap n r w:=forall v,fits r v->Sections.before v n<=Sections.before w n.
Definition floorAt n r w:=forall v,fits r v->Sections.before w n<=Sections.before v n.
Definition fixes n r w:=forall v,fits r v->Sections.before v n=Sections.before w n.
Definition paid n r w:=Tight (graph n r)(Sections.before w).

Theorem upper n r w (ok:located n r)(live:fits r w): cap n r w <-> paid n r w 0 n.
Proof.
 pose proof(proj1(precise _ _ ok _)live)as h. split.
 - intro bound. destruct(inspect _ _ ok)as[bad|[a [b c]]].
   + contradiction(rejects _ _ h bad).
   + destruct(reduce _ _ _ _ c)as[_ [yes [_ [p [q [path eq]]]]]].
     specialize(bound b yes). pose proof(debit _ _ _ _ _ _ h path).
     apply(extract _ _ _ _ _ _ h path). cbn [Sections.before] in *;lia.
 - intros path v fitsV.
   pose proof(transfer _ _ _ _ _ (proj1(precise _ _ ok _)fitsV) path).
   cbn [Sections.before] in *;lia.
Qed.

Theorem lower n r w (ok:located n r)(live:fits r w):floorAt n r w <-> paid n r w n 0.
Proof.
 pose proof(proj1(precise _ _ ok _)live)as h. split.
 - intro bound. destruct(inspect _ _ ok)as[bad|[a [b c]]].
   + contradiction(rejects _ _ h bad).
   + destruct(reduce _ _ _ _ c)as[yes [_ [[p [q [path eq]]] _]]].
     specialize(bound a yes). pose proof(debit _ _ _ _ _ _ h path).
     apply(extract _ _ _ _ _ _ h path). cbn [Sections.before] in *;lia.
 - intros path v fitsV.
   pose proof(transfer _ _ _ _ _ (proj1(precise _ _ ok _)fitsV) path).
   cbn [Sections.before] in *;lia.
Qed.

Theorem total n r w (ok:located n r)(live:fits r w):
 fixes n r w <-> paid n r w 0 n /\ paid n r w n 0.
Proof.
 rewrite <-(upper _ _ _ ok live),<-(lower _ _ _ ok live).
 unfold fixes,cap,floorAt. split.
 - intro h;split;intros v m;rewrite(h v m);lia.
 - intros[l u] v m;apply Nat.le_antisymm;auto.
Qed.

Definition stable e (h d:Label):=(forall x,d x<=1) /\
 forall x y a b,In(x,(y,(a,b)))e->h y+b=h x+a->d y<=d x.
Definition moved w (d:Label):=switches (fun i=>Sections.before w i+d i).

Theorem rival n r w (ok:located n r)(live:fits r w) d
 (shift:stable (graph n r)(Sections.before w)d):
 fits r(moved w d) /\ d 0+Sections.before(moved w d)n=Sections.before w n+d n.
Proof.
 pose proof(proj1(precise _ _ ok _)live)as h.
 assert(good:respects(graph n r)(fun i=>Sections.before w i+d i)).
 { intros x y a b edge. specialize(h _ _ _ _ edge).
   destruct shift as[u v]. specialize(u y). specialize(v _ _ _ _ edge). lia. }
 split;[exact(model _ _ _ ok good)|].
 exact(real _ _ _ n good (Nat.le_refl n)).
Qed.
