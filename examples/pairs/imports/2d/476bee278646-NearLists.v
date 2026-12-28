(* From the four individual tests to row differences, then to a lower
   bound on the distance to the very first compatible row. *)
From Stdlib Require Import List ZArith Lia Bool.
Require Import CheckPascal PolynomialRows SplitRows FourTests PanelFacts.
Open Scope Z_scope.
Import ListNotations.

Definition cross p q u v (a b:list Z) :=
  flat_map (fun i=>map (fun j=>v*q*i+u*p*j) b) a.
Lemma cross_at p q u v a b n :
   u*p+v*q=1 -> onList p a n -> onList q b n ->
   onList (p*q) (cross p q u v a b) n.
Proof.
  intros E [i [I [g G]]] [j [J [h H]]].
  exists (v*q*i+u*p*j). split.
  - apply in_flat_map. exists i;split;[exact I|]. apply in_map_iff;exists j;auto.
  - exists (v*g+u*h). replace ((v*g+u*h)*(p*q)) with
        (v*q*(g*p)+u*p*(h*q)) by ring.
    rewrite <-G,<-H.
    replace (v*q*(n-i)+u*p*(n-j)) with (n*(u*p+v*q)-(v*q*i+u*p*j)) by ring.
    rewrite E;ring.
Qed.

Definition oddPart := 131071*524287*8191*29.
Definition pair := cross 131071 524287 174761 (-43690) r131071 r524287.
Definition triple := cross (131071*524287) 8191 5452 (-45739838133) pair r8191.
Definition residues := cross (131071*524287*8191) 29 22 (-427009277578557) triple r29.

Lemma all_four x : (oddPart | poly 24 x - bill top) -> onList oddPart residues x.
Proof.
  intro E. unfold oddPart,residues,triple,pair.
  repeat (apply cross_at; [reflexivity| |]).
  - apply list131071. eapply Z.divide_trans;[|exact E]. exists (524287*8191*29);reflexivity.
  - apply list524287. eapply Z.divide_trans;[|exact E]. exists (131071*8191*29);reflexivity.
  - apply list8191. eapply Z.divide_trans;[|exact E]. exists (131071*524287*29);reflexivity.
  - apply list29. eapply Z.divide_trans;[|exact E]. exists (131071*524287*8191);reflexivity.
Qed.

(* The list contains one row per neighborhood. Each receives its
   own depth, rather than a common depth with repeated subcases. *)
Definition centers : list Z := [745796149929803945917379772432;178400266446461013559691706385;
  24464713247830711988125696049;499352116824581872449064982882;
  466700991910167453843226361874;179379777195498859309408280515;
  275464778023955709909155184659;203143213966419205372666896260;
  289461748096466262929478516756;311549565077232490604981195013;
  136321471261911361158368985109;5655710720562906102377163270;
  210309671266402696533267972118;267679655996716642729010086919;
  605365128227463347189558804503;404392018873277521885243148296;
  287005584811759401605139529752;678458345502511405326476222473;
  653986554496581894142119821322;967900867234162416992634109963;
  503629339495971657776667230220;755590518450185327958027272205;
  590942251530101013787199143950;1217167013296867443278533361679].

Fixpoint separate (xs:list Z) : bool :=
  match xs with []=>true
  | a::zs=>forallb (fun z=>negb (a=?z)) zs && separate zs end.
Lemma separate_ok xs : separate xs=true -> NoDup xs.
Proof.
  induction xs;[constructor|]. cbn [separate].
  rewrite Bool.andb_true_iff,forallb_forall.
  intros [D E]. constructor;[intro H;specialize(D _ H);rewrite Z.eqb_refl in D;discriminate|auto].
Qed.
Lemma isolation : NoDup centers.
Proof. apply separate_ok;vm_compute;reflexivity. Qed.
Lemma sample : forall z, In z centers -> (bits 118 | poly 24 z).
Proof. exact (test_ok 24 70 centers ltac:(vm_compute;reflexivity)). Qed.
Lemma cost_max : forall z, In z centers -> (cost z centers<=20)%nat.
Proof.
  assert (A:forallb (fun x=>Nat.leb (cost x centers) 20) centers=true)
    by (vm_compute;reflexivity).
  rewrite forallb_forall in A;intros;apply Nat.leb_le, A;assumption.
Qed.
Definition precision d z := (d+22-cost z centers)%nat.

Lemma one_near x d : (91<=d<=96)%nat ->
  (bits (d+22) | poly 24 x) ->
  (forall z, In z centers -> ~(bits (precision d z) | z-x)) -> False.
Proof.
  intros range D A.
  pose proof (monic 24) as G.
  destruct (proj2 (proj2 G) x) as [g [Y T]]. rewrite Z.mul_1_l in Y.
  apply (obstruction false 0 1 (leading 24) (second 24) centers x eq_refl).
  apply (interpolate false 1 23 centers eq_refl isolation _ _ _ Y).
  intros z I. destruct (far _ _ (A z I)) as [Nx Dx].
  apply (strip _ _ _ (d+22)%nat Nx).
  - unfold precision in Dx. pose proof (cost_max z I). lia.
  - rewrite <-T. apply Z.divide_sub_r;[apply (lower _ 118);[lia|apply sample;assumption]|assumption].
Qed.

Definition edge := 469474466890083391137189265517930803544114933894656186.
Definition inv := 1076936752420602916047089343947.

Definition distance (m j:Z) q a y :=
   let r := y mod m in
   r + m * Z.land ((a-r)*j) (Z.ones (Z.of_nat q)).
Lemma walk m j q x a y : 0<m -> 0<=x -> (bits q | m*j-1) ->
   (bits q | a-x) -> (m | x-y) -> distance m j q a y<=x.
Proof.
  intros M X [i I] [v V] [w W].
  set (r:=y mod m).
  assert (R:x mod m=r) by (unfold r;replace x with (y+w*m) by lia;apply Z.mod_add;lia).
  pose proof (Z.div_mod x m ltac:(lia)) as D. rewrite R in D.
  pose proof (positive q) as P.
  assert (S:(bits q | (a-r)*j - x/m)).
  { exists (v*j+(x/m)*i). replace ((v*j+x/m*i)*bits q)
      with ((v*bits q)*j+x/m*(i*bits q)) by ring.
    rewrite <-I,<-V. replace (a-r) with (a-x+m*(x/m)) by lia. ring. }
  destruct S as [b B]. unfold distance;fold r.
  rewrite Z.land_ones by lia.
  change (r + m * (((a-r)*j) mod bits q) <= x).
  replace ((a-r)*j) with (x/m+b*bits q) by lia.
  rewrite Z.mod_add by lia.
  pose proof (Z.mod_le _ (bits q) (Z.div_pos _ _ X M) P). nia.
Qed.

Definition delayed (d:nat) last :=
  let diffs:= map (fun y=>(y-edge) mod oddPart) residues in
  forallb (fun z=>
    let q:=precision d z in
    forallb (fun r=>Z.leb (last-edge)
      (r+oddPart*Z.land ((z-edge-r)*inv) (Z.ones (Z.of_nat q)))) diffs) centers.
Lemma first_row d last n :
   (91<=d<=96)%nat -> delayed d last=true ->
   edge<=n -> (bits (d+22) | poly 24 n) -> (oddPart | poly 24 n - bill top) ->
   last<=n.
Proof.
  intros L K A D H.
  destruct (Z_le_gt_dec last n);[assumption|].
  exfalso. apply (one_near _ _ L D). intros z Z0 X.
  destruct (all_four n H) as [y [Y E]].
  unfold delayed in K. rewrite forallb_forall in K. specialize (K z Z0).
  rewrite forallb_forall in K. specialize (K _ (in_map (fun y=>(y-edge) mod oddPart) _ _ Y)).
  apply Z.leb_le in K.
  assert (Q:(precision d z<=100)%nat).
  { assert (B:forallb (fun u=>Nat.leb 18 (cost u centers)) centers=true) by (vm_compute;reflexivity).
    rewrite forallb_forall in B. specialize (B z Z0). apply Nat.leb_le in B.
    unfold precision;lia. }
  assert (M:(bits (precision d z) | oddPart*inv-1)).
  { apply (lower _ 100 _ Q). exists 13867598454111990. reflexivity. }
  assert (F:distance oddPart inv (precision d z) (z-edge) (y-edge)<=n-edge).
  { apply walk;[reflexivity|lia|exact M| |].
    - replace (z-edge-(n-edge)) with (z-n) by ring;assumption.
    - replace (n-edge-(y-edge)) with (n-y) by ring;assumption. }
  assert (U:last-edge<=n-edge) by (eapply Z.le_trans;[exact K|exact F]).
  lia.
Qed.
