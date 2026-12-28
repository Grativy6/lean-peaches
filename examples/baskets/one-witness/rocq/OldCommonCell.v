From Stdlib Require Import ZArith Reals Lia Lra.
Require Import OldLattice OldFineGrid OldLens.
Open Scope R_scope.
Local Abbreviation K := R.
Local Abbreviation embed := IZR.

Definition eval (c : Curve) (x y : K) :=
  (embed (aa c)*x+embed (bb c)*y+embed (dd c))*x +
    (embed (cc c)*y+embed (ee c))*y + embed (ff c).

Definition wall (i : Num) :=
  embed i / 2000000.

Definition disc (c : Curve) :=
  (bb c * bb c - 4 * aa c * cc c)%Z.

Definition det (c : Curve) :=
  (4*aa c*cc c*ff c + bb c*dd c*ee c - aa c*ee c*ee c - cc c*dd c*dd c - bb c*bb c*ff c)%Z.

Definition glide (l h : Num) (r : K) :=
  (1-r)*wall l + r*wall h.

Definition InRange (x y : R) :=
  844 <= x /\ x <= 846 /\ -86620651 <= 1000000*y /\ 1000000*y <= -86168726.

Definition World (x y:R) := 838<=x /\ x<=852 /\ -89<=y /\ y<=-84.
Definition Together (x y:R) :=
  (eval original x y<0 /\ eval rival x y<0) \/ (0<eval original x y /\ 0<eval rival x y).

Theorem shapes_law : (0 < disc original)%Z /\ (disc rival < 0)%Z /\
    det original <> 0%Z /\ det rival <> 0%Z.
Proof. repeat split;vm_compute;discriminate || reflexivity. Qed.

Theorem vertex_law (c:Curve) (i j:Z) :
    IZR (value c i j scale) = 2000000^2 * eval c (wall i) (wall j).
Proof.
  unfold value,eval,wall,scale.
  repeat first [rewrite plus_IZR | rewrite mult_IZR]. field.
Qed.

Theorem lift_law (i j:Z) (free:~Conflict i j)
    (r:(-173241304<=j<= -172337450)%Z) (g:onGrid scale i j) : Together (wall i) (wall j).
Proof.
  assert (m:0<2000000^2) by nra.
  destruct (aligned_law i j r g free) as [[a b]|[a b]].
  - left. apply IZR_lt in a,b. rewrite vertex_law in a. rewrite vertex_law in b.
    split;apply (Rmult_lt_reg_l _ _ _ m);rewrite Rmult_0_r;assumption.
  - right. apply IZR_lt in a,b. rewrite vertex_law in a. rewrite vertex_law in b.
    split;apply (Rmult_lt_reg_l _ _ _ m);rewrite Rmult_0_r;assumption.
Qed.

Theorem ordered_law (x y u v:R) (p:World x y) (q:World u v)
    (hx:x<=u) (hy:v<=y) : eval original x y <= eval original u v.
Proof.
  destruct p as [a1 [a2 [a3 a4]]]. destruct q as [b1 [b2 [b3 b4]]].
  assert (xx:0<=(u-x)*(290*(x+u)-1623*v-198825)) by (apply Rmult_le_pos;lra).
  assert (yy:0<=(y-v)*(1623*x+245*(y+v)-274110)) by (apply Rmult_le_pos;lra).
  unfold eval,original. cbn [conic aa bb cc dd ee ff fst snd]. lra.
Qed.

Definition Span (view:Plan) (l h:Z) (x:K) :=
  ShowCut view l /\ ShowCut view h /\
  ((l=h /\ x=wall l) \/ ((l<h)%Z /\ (h<=l+2)%Z /\ wall l<x /\ x<wall h /\
    forall j:Z, ShowCut view j -> ((j<=l)%Z \/ (h<=j)%Z))).

Definition Same (view:Plan) (x y:K) :=
  forall j:Z, ShowCut view j -> (x<=wall j <-> y<=wall j) /\ (wall j<=x <-> wall j<=y).

Theorem wall_law (a b:Z) (h:(a<=b)%Z) : wall a <= wall b.
Proof. apply IZR_le in h. unfold wall. lra. Qed.

Theorem span_law (view:Plan) (x:K) : exists l h:Z, Span view l h x.
Proof.
  set (l:=(up (2000000*x)-1)%Z).
  destruct (archimed (2000000*x)) as [a b].
  assert (left:wall l<=x) by (unfold wall,l;rewrite minus_IZR;lra).
  assert (right:x<wall (l+1)%Z) by (unfold wall,l;rewrite plus_IZR,minus_IZR;lra).
  destruct (visible_dec view l) as [known|lost].
  - destruct (Req_dec x (wall l)) as [atL|diff].
    + exists l,l. repeat split;auto.
    + destruct (visible_dec view (l+1)%Z) as [ready|skip].
      * exists l,(l+1)%Z. split;[assumption|]. split;[assumption|]. right.
        repeat split; try lia;try lra.
      * assert (live:ShowCut view (l+1+1)%Z) by (destruct (adjacent_law view (l+1)%Z);tauto).
        exists l,(l+1+1)%Z. split;[assumption|]. split;[assumption|]. right.
        assert (bound:wall (l+1)%Z<=wall (l+1+1)%Z) by (apply wall_law;lia).
        repeat split;try lia;try lra. intros j t.
        assert (j<>(l+1)%Z) by (intro e;subst;tauto). lia.
  - assert (pl:ShowCut view (l-1)%Z).
    { destruct (adjacent_law view (l-1)%Z) as [h|h]. exact h. replace (l-1+1)%Z with l in h by lia. tauto. }
    assert (ph:ShowCut view (l+1)%Z) by (destruct (adjacent_law view l);tauto).
    exists (l-1)%Z,(l+1)%Z. split;[assumption|]. split;[assumption|]. right.
    assert (wall (l-1)%Z<wall l) by (unfold wall; rewrite minus_IZR; lra).
    repeat split;try lia;try lra. intros j t. assert (j<>l) by (intro e;subst;tauto). lia.
Qed.

Theorem same_law {view:Plan} (l h:Z) (x y:K) (sx:Span view l h x) (sy:Span view l h y) :
   Same view x y.
Proof.
  intros j live. destruct sx as [_ [_ [[a b]|[a [_ [b [c f]]]]]]];
    destruct sy as [_ [_ [[p q]|[p [_ [q [r _]]]]]]].
  - rewrite b,q. tauto.
  - lia.
  - lia.
  - destruct (f j live) as [u|u];pose proof (wall_law _ _ u);split;split;intros;lra.
Qed.

Theorem glide_law {view:Plan} (l h:Z) (x t:K) (s:Span view l h x) (a:0<t) (b:t<1) :
    Span view l h (glide l h t).
Proof.
  destruct s as [L [H s]]. split;[assumption|]. split;[assumption|].
  destruct s as [[e _]|[e [k [u [v m]]]]].
  - left. split. exact e. rewrite e. unfold glide. ring.
  - right. split. exact e. split. exact k.
    assert (p:0<t*(wall h-wall l)) by (apply Rmult_lt_0_compat;lra).
    assert (q:0<(1-t)*(wall h-wall l)) by (apply Rmult_lt_0_compat;lra).
    unfold glide. split;[lra|]. split;[lra|exact m].
Qed.

Theorem step_law (l h:Z) (s:(h<=l+2)%Z) : wall h-wall l<=2/2000000.
Proof. pose proof (wall_law _ _ s). unfold wall in *. rewrite plus_IZR in H. lra. Qed.

Theorem contained_law {view:Plan} (l h:Z) (x:K) (s:Span view l h x) :
    wall l <= x /\ x <= wall h /\ x-wall l <= 2/2000000 /\ wall h-x <= 2/2000000.
Proof.
  destruct s as [_ [_ [[e ->]|[_ [k [p [q _]]]]]]].
  - rewrite e. repeat split;lra.
  - pose proof (step_law _ _ k). repeat split;lra.
Qed.

Theorem range_law {view:Plan} (x y:K) (i j:Z) (safe:Clean view) (ci:ShowCut view i) (cj:ShowCut view j)
    (ok:InRange x y)
    (a:x-wall i<=2/2000000) (b:wall i-x<=2/2000000)
    (c:y-wall j<=2/2000000) (d:wall j-y<=2/2000000) :
    World (wall i) (wall j) /\ Together (wall i) (wall j).
Proof.
  destruct ok as [x1 [x2 [y1 y2]]].
  split.
  - repeat split;lra.
  - unfold wall in a,b,c,d. apply lift_law.
    + exact (allowed_law safe ci cj).
    + split; apply le_IZR;lra.
    + unfold onGrid,scale.
      repeat split;apply le_IZR;rewrite mult_IZR;lra.
Qed.

Theorem crossing_law {view:Plan} (safe:Clean view) (x y:K) (l h i j:Z)
    (ok:InRange x y) (eq:eval original x y=0) (sx:Span view l h x) (sy:Span view i j y) :
    eval rival (wall l) (wall j) < 0 /\ 0 < eval rival (wall h) (wall i).
Proof.
  destruct (contained_law l h x sx) as [x1 [x2 [x3 x4]]].
  destruct (contained_law i j y sy) as [y1 [y2 [y3 y4]]].
  destruct (range_law x y l j safe (proj1 sx) (proj1 (proj2 sy)) ok x3 (ltac:(lra)) (ltac:(lra)) y4) as [a s].
  destruct (range_law x y h i safe (proj1 (proj2 sx)) (proj1 sy) ok (ltac:(lra)) x4 y3 (ltac:(lra))) as [b t].
  destruct ok as [p [q [r w]]].
  assert (here:World x y) by (repeat split;lra).
  pose proof (ordered_law _ _ _ _ a here x1 y2).
  pose proof (ordered_law _ _ _ _ here b x2 y1).
  destruct s,t;split;lra.
Qed.

Theorem mimic_law {view:Plan} (safe:Clean view) (x y:K) (ok:InRange x y) (eq:eval original x y=0) :
    exists u v:K, eval rival u v=0 /\ Same view x u /\ Same view y v.
Proof.
  destruct (span_law view x) as [l [h s]].
  destruct (span_law view y) as [i [j t]].
  destruct (crossing_law safe x y l h i j ok eq s t) as [neg gt].
  set (g:=fun z:K => eval rival (glide l h z) (glide i j (1-z))).
  assert (cont:continuity g).
  { unfold g,eval,glide. intro z. reg. }
  assert (a:g 0<0).
  { replace (g 0) with (eval rival (wall l) (wall j));[exact neg|].
    unfold g,glide,eval. ring. }
  assert (b:0<g 1).
  { replace (g 1) with (eval rival (wall h) (wall i));[exact gt|].
    unfold g,glide,eval. ring. }
  destruct (IVT g 0 1 cont Rlt_0_1 a b) as [z [[lo hi] hit]].
  assert (pl:0<z) by (destruct (Req_dec z 0);[subst;lra|lra]).
  assert (ph:z<1) by (destruct (Req_dec z 1);[subst;lra|lra]).
  exists (glide l h z),(glide i j (1-z)).
  exact (conj hit (conj (same_law _ _ _ _ s (glide_law _ _ _ _ s pl ph))
     (same_law _ _ _ _ t (glide_law i j y (1-z) t (ltac:(lra)) (ltac:(lra)))))).
Qed.
