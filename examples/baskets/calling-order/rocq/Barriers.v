From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Candidates Inspect SmallMessages LocalTalk ColorCover Panel.
Import ListNotations.
Open Scope N_scope.


Definition Tip := (N*(N*(N*N)))%type.
Definition Fork := (N*list Tip)%type.
Definition Wall := (N*list Fork)%type.
Definition Route := (N*(N*(N*list Wall)))%type.
Definition paints (ms:list N) := cover ms (filter (fun i=>existsb (fun m=>N.testbit m i) ms) ten) 0 0.
Theorem paints_law (ms:list N) (f:N->bool) (p:paints ms=true) :
    exists m, In m ms /\ exists b,Mono f m b.
Proof. exact (cover_law _ _ _ p). Qed.
Definition fits (j k a b c i:N) :=
  (N.ltb i 120 && N.testbit a (see i 0)) &&
     (N.testbit b (see i j) && N.testbit c (see i k)).
Definition stuck (l x y z:N) :=
  negb (N.eqb (Panel.head x) (Panel.head y)) &&
    (N.eqb (see x l) (see y l) ||
       (negb (N.eqb (Panel.head x) (Panel.head z)) && negb (N.eqb (Panel.head y) (Panel.head z)))).
Definition checkTip (j k l a b:N) (m:Tip) :=
  let '(c,(x,(y,z))):=m in
  (fits j k a b c x && fits j k a b c y) &&
    (fits j k a b c z && stuck l x y z).
Definition checkFork (j k l a:N) (f:Fork) :=
  paints (map fst (snd f)) && forallb (checkTip j k l a (fst f)) (snd f).
Definition checkWall (j k l:N) (w:Wall) :=
  paints (map fst (snd w)) && forallb (checkFork j k l (fst w)) (snd w).
Definition checkRoute (v:Route) := forallb (checkWall (fst v) (fst (snd v)) (fst (snd (snd v)))) (snd (snd (snd v))).

Local Opaque see Panel.head star rows choices.
Theorem final_law (p:Plan) (r:N->N) (l x y z:N)
    (s:stuck l x y z=true)
    (diff:forall i j,i<120 -> j<120 ->
      (i=x \/ i=y \/ i=z) -> (j=x \/ j=y \/ j=z) ->
      output (step p (r (see i l)))=output (step p (r (see j l))) -> Panel.head i=Panel.head j)
    (hx:x<120) (hy:y<120) (hz:z<120) : False.
Proof.
  unfold stuck in s. rewrite andb_true_iff,orb_true_iff in s.
  repeat rewrite andb_true_iff in s. repeat rewrite negb_true_iff in s.
  repeat rewrite N.eqb_neq in s. rewrite N.eqb_eq in s.
  assert (eq:forall i j,i<120 -> j<120 ->
      (i=x \/ i=y \/ i=z) -> (j=x \/ j=y \/ j=z) ->
      probe p (r (see i l))=probe p (r (see j l)) -> Panel.head i=Panel.head j).
  { intros i j hi hj a b e. apply (diff i j hi hj a b). unfold step. now rewrite e. }
  destruct s as [xy s].
  assert (ab:probe p (r (see x l))<>probe p (r (see y l))) by (intro q;apply xy;apply eq;auto).
  destruct s as [a|[b c]]. rewrite a in ab. contradiction.
  assert (ac:probe p (r (see x l))<>probe p (r (see z l))) by (intro q;apply b;apply eq;auto).
  assert (bc:probe p (r (see y l))<>probe p (r (see z l))) by (intro q;apply c;apply eq;auto).
  destruct (probe p (r (see x l))), (probe p (r (see y l))), (probe p (r (see z l)));congruence.
Qed.

Theorem obstruction_law {u:N} {g:N->Code} {r:N->N} (G:Fan u g r)
    (p:Plan) (j k l:N) (win:forall i,i<120 ->
     play p (r (see i 0)) (r (see i j)) (r (see i k)) (r (see i l))=g (Panel.head i))
    (a:N) (fs:list Fork) (cert:checkWall j k l (a,fs)=true)
    (m:bool) (A0:Mono (fun i=>probe p (r i)) a m) : False.
Proof.
  set (q:=branch p m). unfold checkWall in cert. cbn [fst snd] in cert.
  apply andb_true_iff in cert. destruct cert as [cf cft].
  destruct (paints_law _ (fun i=>probe q (r i)) cf) as [b [ib [n B0]]].
  apply in_map_iff in ib. destruct ib as [[b' ts] [e it]]. cbn [fst] in e. subst b'.
  pose proof (proj1 (forallb_forall _ _) cft _ it) as ct.
  unfold checkFork in ct. cbn [fst snd] in ct. apply andb_true_iff in ct.
  set (v:=branch q n).
  destruct (paints_law _ (fun i=>probe v (r i)) (proj1 ct)) as [c [ic [o C0]]].
  apply in_map_iff in ic. destruct ic as [[c' [x [y z]]] [e iw]]. cbn [fst] in e. subst c'.
  pose proof (proj1 (forallb_forall _ _) (proj2 ct) _ iw) as h.
  cbn [checkTip] in h. repeat rewrite andb_true_iff in h.
  destruct h as [[hx hy] [hz st]]. set (w:=branch v o).
  assert (localStep:forall i,fits j k a b c i=true ->
      i<120 /\ output (step w (r (see i l)))=g (Panel.head i)).
  { intros i t. unfold fits in t. repeat rewrite andb_true_iff in t.
    destruct t as [[sz f] [s t]]. apply N.ltb_lt in sz. split. exact sz.
    pose proof (win _ sz) as d. unfold play in d.
    assert (t1:step p (r (see i 0))=q) by (apply (f_equal (branch p));exact (A0 _ f)).
    assert (t2:step q (r (see i j))=v) by (apply (f_equal (branch q));exact (B0 _ s)).
    assert (t3:step v (r (see i k))=w) by (apply (f_equal (branch v));exact (C0 _ t)).
    now rewrite t1,t2,t3 in d. }
  assert (each:forall i,i=x \/ i=y \/ i=z -> fits j k a b c i=true).
  { intros i [-> | [-> | ->]];assumption. }
  refine (final_law w r l x y z st _ (proj1 (localStep _ hx))
      (proj1 (localStep _ hy)) (proj1 (localStep _ hz))).
  intros i t hi ht pi pt eq.
  apply (proj2 (proj2 (G _ (proj1 (world_law _ hi)))) _ (proj1 (world_law _ ht))).
  now rewrite <- (proj2 (localStep _ (each _ pi))), <- (proj2 (localStep _ (each _ pt))).
Qed.
