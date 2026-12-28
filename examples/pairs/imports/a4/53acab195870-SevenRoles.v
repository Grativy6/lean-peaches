(* The observer fixes six incident entries. The arm adds a seventh
   and the two far vertices rule out six more edges by distance. Only eight Boolean choices remain after
   choosing an arm to the distance-two vertex. Check them all. *)
From Stdlib Require Import Arith List Bool Lia.
Require Import Readers Neighbour VisibleRows FixedObserver AtLeastSeven Names.
Import ListNotations.

Inductive role := Eye | Arm | Side | Bend | Join | End1 | End2.
Definition eqRole (x y:role) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition positions := [Eye;Arm;Side;Bend;Join;End1;End2].
Definition Seven : Labels.
Proof.
  refine {|V:=role;eqV:=eqRole;names:=positions|}.
  - unfold positions;repeat constructor;cbn;intuition congruence.
  - intros [];unfold positions;cbn;tauto.
Defined.

Record pattern := wire {
 ab:bool; ac:bool; bc:bool; bz:bool; cz:bool;
 zx:bool; zy:bool; xy:bool }.
Definition line p i j :=
 match i,j with
 | Eye,Arm | Arm,Eye | Eye,Side | Side,Eye | Eye,Bend | Bend,Eye
 | Arm,Join | Join,Arm => true
 | Arm,Side | Side,Arm =>ab p
 | Arm,Bend | Bend,Arm =>ac p
 | Side,Bend | Bend,Side =>bc p
 | Side,Join | Join,Side =>bz p
 | Bend,Join | Join,Bend =>cz p
 | Join,End1 | End1,Join =>zx p
 | Join,End2 | End2,Join =>zy p
 | End1,End2 | End2,End1 =>xy p
 | _,_=>false
 end.
Definition closed := wire true false true false false true true true.
Definition other := wire false true true false false true true true.
Definition dense p := forallb (fun v=>
 let d:=length (neighbours Seven (line p) v) in (2<=?d)&&(d<=?3)) positions
 && test Seven (neighbours Seven (line p)) Eye 2.
Definition must p :=
 (Bool.eqb (ab p) (negb (ac p))) && bc p && negb (bz p) && negb (cz p)
  && zx p && zy p && xy p.

Definition binary (f:bool->bool) := f false && f true.
Lemma branch f : binary f=true -> forall b,f b=true.
Proof. unfold binary;rewrite andb_true_iff;intros [A B] [];assumption. Qed.
Lemma cases8 :
 binary (fun a=>binary (fun b=>binary (fun c=>binary (fun d=>
 binary (fun e=>binary (fun f=>binary (fun g=>binary (fun h=>
  let p:=wire a b c d e f g h in negb (dense p) || must p))))))))=true.
Proof. vm_compute;reflexivity. Qed.
Theorem class p : dense p=true -> p=closed \/ p=other.
Proof.
  destruct p as [a b c d e f g h];intro P.
  pose proof (branch _ cases8 a) as T.
  pose proof (branch _ T b) as W.
  pose proof (branch _ (branch _ (branch _ (branch _ (branch _
      (branch _ W c) d) e) f) g) h) as H.
  cbv beta zeta in H. rewrite P in H. cbn [negb orb must ab ac bc bz cz zx zy xy] in H.
  clear P T W;unfold must in H;cbn [ab ac bc bz cz zx zy xy] in H.
  repeat rewrite andb_true_iff in H;rewrite !negb_true_iff in H.
  destruct a,b;cbn in H;unfold closed,other;intuition congruence.
Qed.
Definition turn r := match r with Side=>Bend|Bend=>Side|_=>r end.
Lemma turn_back x : turn (turn x)=x.
Proof. now destruct x. Qed.
Lemma turned i j : line other (turn i) (turn j)=line closed i j.
Proof. now destruct i,j. Qed.

Section Identify.
Variable L:Labels.
Implicit Types (g:Graph L) (o a b c z x y:V L).

Definition label o a b c z x y (r:role) :=
  match r with Eye=>o|Arm=>a|Side=>b|Bend=>c|Join=>z|End1=>x|End2=>y end.
Definition record g a b c z x y :=wire
   (adj L g a b) (adj L g a c) (adj L g b c) (adj L g b z)
   (adj L g c z) (adj L g z x) (adj L g z y) (adj L g x y).
Lemma excluded g o a x : adj L g o a=true -> 2<dist L g o x -> adj L g a x=false.
Proof.
  intros E D;apply not_true_is_false;intro V.
  apply first_ring in E;pose proof (far_bound _ _ o _ _ V);lia.
Qed.
Lemma absent g o x : 2<dist L g o x -> adj L g o x=false.
Proof. intro H;apply not_true_is_false;rewrite first_ring;lia. Qed.
Lemma as_roles g o a b c z x y : length (names L)<=7 -> Frame L g o a b c z x y ->
   layout Seven L (line (record g a b c z x y)) g (label o a b c z x y).
Proof.
  intros H [Q T U D X Y A]. split.
  - apply match_order;[exact U|exact H].
  - assert (P:adj L g o a=true) by (apply T;cbn;auto).
    assert (R:adj L g o b=true) by (apply T;cbn;auto).
    assert (S:adj L g o c=true) by (apply T;cbn;auto).
    assert (W:adj L g o z=false) by (apply not_true_is_false;rewrite first_ring;lia).
    pose proof (absent _ _ _ X);pose proof (absent _ _ _ Y).
    pose proof (excluded _ _ _ _ P X);pose proof (excluded _ _ _ _ P Y).
    pose proof (excluded _ _ _ _ R X);pose proof (excluded _ _ _ _ R Y).
    pose proof (excluded _ _ _ _ S X);pose proof (excluded _ _ _ _ S Y).
    intros [] [];cbn [line label record ab ac bc bz cz zx zy xy];
      try apply simple;try reflexivity;try assumption;rewrite sym;first [reflexivity|assumption].
Qed.

Theorem canonical g : length (names L)<=7 -> acts L g -> leaf L g=false ->
      exists f, layout Seven L (line closed) g f.
Proof.
  intros H V M. destruct (obtain_frame _ _ V M) as [o [a [b [c [z [x [y F]]]]]]].
  pose proof (as_roles _ _ _ _ _ _ _ _ H F) as T.
  set (f:=label _ _ _ _ _ _ _) in T;set (p:=record _ _ _ _ _ _ _) in T.
  assert (D:dense p=true).
  { unfold dense. apply andb_true_iff;split.
    - rewrite forallb_forall. intros i _;rewrite andb_true_iff,Nat.leb_le,Nat.leb_le.
      rewrite <- (at_degree _ _ _ _ _ T i).
      split;[now apply at_least|apply cap].
    - rewrite <- (test_pull _ _ _ _ _ T Eye 2). exact (yes _ _ _ _ _ _ _ _ _ F). }
  destruct (class _ D) as [P|P];rewrite P in T.
  - now exists f.
  - destruct T as [[I U] E]. exists (fun r=>f (turn r));split.
    + split.
      * intros i j B;apply I in B;rewrite <- (turn_back i),<- (turn_back j),B;reflexivity.
      * intro v;destruct (U v) as [u <-]. exists (turn u);now rewrite turn_back.
    + intros i j;rewrite E;apply turned.
Qed.

Theorem unique_high g h : length (names L)<=7 ->
  acts L g -> acts L h -> leaf L g=false -> leaf L h=false -> same_shape L g h.
Proof.
  intros P A B G H. destruct (canonical _ P A G) as [f F],(canonical _ P B H) as [t T].
  exact (equal_from_shapes _ _ _ _ _ _ _ F T (Nat.lt_0_succ _)).
Qed.
End Identify.
