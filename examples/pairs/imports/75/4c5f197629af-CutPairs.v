(* Repeated binary coordinate axes in the order A,B,C,D,AB,AC,AD. *)
From Stdlib Require Import ZArith Lia Bool.
Require Import SevenDesk.
Open Scope Z_scope.

Record cuts := mk { a:Z; b:Z; c:Z; d:Z; u:Z; v:Z; w:Z }.

Definition sound t :=
  0<=a t /\ 0<=b t /\ 0<=c t /\ 0<=d t /\ 0<=u t /\ 0<=v t /\ 0<=w t.
Definition shape t :=
  packet (a t+b t+v t+w t) (a t+c t+u t+w t) (a t+d t+u t+v t)
    (b t+c t+u t+v t) (b t+d t+u t+w t) (c t+d t+v t+w t)
    (a t+b t+c t+d t+4*u t).
Definition direct t i j k l :=
  a t*i^2+b t*j^2+c t*k^2+d t*l^2+u t*(i+j)^2+v t*(i+k)^2+w t*(i+l)^2.
Definition realized y := exists t,sound t /\ same (shape t) y.

Theorem balanced t : total (shape t)=0.
Proof. unfold total,shape,packet;cbn [vec];ring. Qed.

Theorem physical t i j k l (h:i+j+k+l=0) :
    read (mark i j k l) (shape t)=direct t i j k l.
Proof.
  replace l with (-(i+j+k)) by lia.
  unfold read,total,mark,shape,packet,direct;cbn [vec];ring.
Qed.

Definition change i :=
  match i with
  | ab => mk 7 7 0 0 (-7) 0 0
  | ac => mk (-7) 0 (-7) 0 0 7 0
  | ad => mk (-7) 0 0 (-7) 0 0 7
  | bc => mk 0 (-7) (-7) 0 0 0 7
  | bd => mk 0 (-7) 0 (-7) 0 7 0
  | cd => mk 0 0 7 7 (-7) 0 0
  | p => mk 0 0 0 0 0 0 0
  end.

Definition add r t :=
  mk (a r+a t) (b r+b t) (c r+c t) (d r+d t) (u r+u t) (v r+v t) (w r+w t).
Definition sub r t :=
  mk (a r-a t) (b r-b t) (c r-c t) (d r-d t) (u r-u t) (v r-v t) (w r-w t).
Definition porch i j := mk 21 21 (393-2*(protocol true j-protocol true i)) 21 21 21 21.
Definition dust i j := add (sub (porch i j) (change i)) (change j).
Definition raw i j := bump (shape (porch i j)) i (-14).

Theorem table i j :
    sound (porch i j) /\ sound (dust i j) /\
    read (protocol false) (shape (porch i j))=read (protocol true) (shape (dust i j)).
Proof. destruct i,j;vm_compute;repeat split;try discriminate. Qed.

Lemma plus r k s :
    shape (add r (change s)) k=shape r k+(if eqSite k s then 14 else 0)-
      (if eqSite k p then 14 else 0).
Proof.
  destruct k,s;unfold shape,packet,add;
    cbv beta iota delta [eqSite site_rec site_rect vec change a b c d u v w];ring.
Qed.

Theorem adjust t i j :
  same (shape (add (sub t (change i)) (change j))) (bump (bump (shape t) i (-14)) j 14).
Proof.
  intro k.
  assert (rest:add (sub t (change i)) (change i)=t).
  { destruct t;unfold add,sub;cbn [a b c d u v w];f_equal;lia. }
  pose proof (plus (sub t (change i)) k i) as back. rewrite rest in back.
  rewrite plus. unfold bump. destruct (eqSite k i),(eqSite k j),(eqSite k p);lia.
Qed.

Lemma off t i e : away t (bump t i e) i.
Proof. intros j ne. unfold bump. destruct (eqSite j i);[contradiction|lia]. Qed.

Theorem rivals i j :
    let y:=shape (porch i j) in let z:=shape (dust i j) in let x:=raw i j in
    let q:=read (protocol false) y in
    realized y /\ realized z /\ possible x q false y /\ possible x q true z /\
    (same y z -> i=j) /\ forall g, read g y=read g z <-> g i=g j.
Proof.
  intros y z x q. destruct (table i j) as [A [B C]].
  assert (e:same z (bump x j 14)) by apply adjust.
  split;[exists (porch i j);split;[assumption|intro;reflexivity]|].
  split;[exists (dust i j);split;[assumption|intro;reflexivity]|].
  split.
  - split;[apply balanced|]. right. split;[reflexivity|]. exists i.
    intros k ne. symmetry. exact (off _ _ _ k ne).
  - split.
    + split;[apply balanced|]. right. split;[exact C|]. exists j.
      intros k ne. rewrite e. exact (off _ _ _ k ne).
    + split.
      * intro eq. specialize (eq i). rewrite e in eq.
        unfold x,raw,bump,y in *. destruct (eqSite i i),(eqSite i j);try contradiction;try assumption;lia.
      * intro g. rewrite (same_read g _ _ e),price. unfold x,raw,y. rewrite price;lia.
Qed.

Definition protects (g:row) := forall x q f l y z,
    realized y -> realized z -> possible x q f y -> possible x q l z ->
    read g y=read g z -> geometry y z.

Theorem exactly g : protects g <-> apart g.
Proof.
  split.
  - intros solve i j eq. destruct (rivals i j) as [y [z [a1 [b1 [tie ans]]]]].
    apply tie. apply agreement;[apply balanced|apply balanced|].
    exact (solve _ _ _ _ _ _ y z a1 b1 (proj2 (ans g) eq)).
  - intros h x q f l y z _ _ e1 e2 eq. intro k. intros _.
    exact (match_check _ _ _ _ _ _ _ h e1 e2 (fun _ => eq) k).
Qed.
