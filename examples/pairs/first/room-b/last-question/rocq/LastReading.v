From Stdlib Require Import Reals Psatz Bool FunctionalExtensionality.


Definition both (a b : Prop) := a /\ b.
Definition one := 1.
Definition two := 2.
Definition three := 3%nat.
Open Scope R_scope.
Inductive Edge := AB | AC | AD | BC | BD | CD.
Inductive Slot := data (i:Edge) | U | V.
Definition Table := Edge -> R.
Definition Packet := Slot -> R.
Definition six (a b c d e f:R) : Table := fun i =>
 match i with AB=>a|AC=>b|AD=>c|BC=>d|BD=>e|CD=>f end.
Definition leftT := six 24 64 17 54 7 47.
Definition rightT := six 22 64 17 54 7 47.
Definition tiedT := six 24 62 17 52 7 45.
Definition parity (x:Table) := -x AB + x AC + x AD + x BC + x BD - x CD.
Definition extra (b:bool) (x:Table) :=
 if b then -7*x AB + 3*x AC + 5*x AD + 21*x BC + 35*x BD - 15*x CD
 else -2*x AB + 4*x AC - x AD + 8*x BC - 2*x BD + 4*x CD.
Definition word b x : Packet :=
 fun i => match i with data j=>x j | U=>parity x | V=>extra b x end.
Definition original b x : Packet := fun i=>sqrt (word b x i).
Record Setting := {
 allowed : Table->Prop;
 valid : forall x, allowed x -> forall b i, 0<=word b x i;
 leftOK : allowed leftT; rightOK : allowed rightT; tiedOK : allowed tiedT
}.
Definition allCases (p:Setting->Prop) := forall z,p z.
Definition Bits := nat->bool.
Definition same (n:nat) (u v:Bits) := forall i, (i<n)%nat -> u i=v i.
Definition flip (n:nat) (u v:Bits) :=
  forall i j, (i<n)%nat -> (j<n)%nat -> u i<>v i -> u j<>v j -> i=j.
Definition near (v p:Packet) := exists i, forall j, j<>i -> v j=p j.
Definition arrives n p t v u := (same n u t /\ near v p) \/ (v=p /\ flip n u t).
Definition enough (z:Setting) {A:Type} (ask:bool->Table->Packet->A) n :=
 exists (write:bool->Table->Packet->Bits) (read:Bits->Packet->A),
 forall b x v u, allowed z x ->
 arrives n (original b x) (write b x (original b x)) v u ->
 read (fun i => if Nat.ltb i n then u i else false) v = ask b x (original b x).
Definition minimum (z:Setting) {A:Type} (ask:bool->Table->Packet->A) b :=
 enough z ask b /\ forall n, enough z ask n -> (b<=n)%nat.
Definition tablePrice z := minimum z (fun _ x _=>x).
Definition packetPrice z := minimum z (fun _ _ p=>p).
Definition protocolPrice z := minimum z (fun b _ _=>b).
Definition completePrice z := minimum z (fun b x p=>(b,x,p)).
Definition validPackets (z:Setting) := forall x, allowed z x -> forall b,
  (forall i, 0<=word b x i) /\ original b x=(fun i=>sqrt (word b x i)).
Definition witnesses (z:Setting) := allowed z leftT /\ allowed z rightT /\ allowed z tiedT.

Definition TableLaw : Prop :=
allCases (fun z => tablePrice z one)
.

Definition PacketLaw : Prop :=
allCases (fun z => packetPrice z two)
.

Definition ProtocolLaw : Prop :=
allCases (fun z => protocolPrice z three)
.

Definition FullLaw : Prop :=
allCases (fun z => completePrice z three)
.

Definition AnchorLaw : Prop :=
allCases (fun z => both (validPackets z) (witnesses z))
.

(* The two check rows give a direction for each faulty coordinate. *)
Definition square (r:Packet) : Packet := fun i=>r i ^ 2.
Definition plain (p:Packet) : Table := fun i=>p (data i).
Definition u (p:Packet) := p U - parity (plain p).
Definition v (b:bool) (p:Packet) := p V - extra b (plain p).
Definition sign : Table := six 1 (-1) (-1) (-1) (-1) 1.
Definition slope (b:bool) : Table :=
 if b then six 7 3 5 21 35 15 else six 2 4 (-1) 8 (-2) (-4).
Definition correct b (p:Packet) : Table :=
 fun i=>if Req_EM_T (v b p) (slope b i * u p)
        then p (data i)-sign i * u p else p (data i).
Definition decode b p := correct b (square p).

Lemma directions b i j : slope b i=slope b j -> i=j.
Proof. destruct b,i,j; cbn [slope six]; intros; first [reflexivity|exfalso;lra]. Qed.
Lemma nonzero b i : slope b i <> 0.
Proof. destruct b,i; cbn [slope six]; lra. Qed.
Lemma sign_sq i : sign i * sign i=1.
Proof. destruct i;cbn [sign six];ring. Qed.

Lemma erase b x y i : (forall j, j<>data i -> y j=word b x j) ->
  u y = sign i * (y (data i)-x i) /\ v b y = slope b i * u y.
Proof.
  intros ok. unfold u,v,extra,parity,plain. destruct b,i; cbn [slope sign six];
    (try rewrite (ok U ltac:(discriminate)));
    (try rewrite (ok V ltac:(discriminate)));
    (try rewrite (ok (data AB) ltac:(discriminate)));
    (try rewrite (ok (data AC) ltac:(discriminate)));
    (try rewrite (ok (data AD) ltac:(discriminate)));
    (try rewrite (ok (data BC) ltac:(discriminate)));
    (try rewrite (ok (data BD) ltac:(discriminate)));
    (try rewrite (ok (data CD) ltac:(discriminate))); cbv [word parity extra]; split; ring.
Qed.

Lemma read_square b x y : near y (word b x) -> correct b y=x.
Proof.
  intros [j outside]. apply functional_extensionality. intro i. unfold correct.
  destruct j as [j| |].
  - destruct (erase _ _ _ j outside) as [a d].
    destruct (Req_EM_T (v b y) (slope b i * u y)) as [line|miss].
    + destruct (Req_EM_T (u y) 0) as [zero|moved].
      * destruct (Req_EM_T (sign j) 0) as [z|nz].
        -- pose proof (sign_sq j). rewrite z in H. lra.
        -- assert (w:y (data j)=x j) by (apply Rmult_eq_reg_l with (sign j); [lra|assumption]).
           assert (wy:y (data i)=x i).
           { assert (eq:{i=j}+{i<>j}) by decide equality.
             destruct eq as [->|ne]; [assumption|]. exact (outside (data i) ltac:(congruence)). }
           rewrite wy,zero. ring.
      * assert (same:slope b i=slope b j) by (apply Rmult_eq_reg_r with (u y); [lra|assumption]).
        apply directions in same. subst i. rewrite a, <-Rmult_assoc, sign_sq. ring.
    + assert (ne:i<>j) by congruence. apply (outside (data i)). congruence.
  - assert (zero:v b y=0).
    { destruct b;unfold v,extra,plain;repeat (rewrite outside by discriminate); cbv [word extra];ring. }
    rewrite outside by discriminate. cbn [word].
    destruct (Req_EM_T (v b y) (slope b i * u y)) as [line|miss]; [|reflexivity].
    assert (no:u y=0) by (apply Rmult_eq_reg_l with (slope b i); [lra|apply nonzero]).
    rewrite no. ring.
  - assert (zero:u y=0).
    { unfold u,parity,plain; repeat (rewrite outside by discriminate); cbv [word parity];ring. }
    rewrite outside by discriminate. cbn [word].
    destruct (Req_EM_T (v b y) (slope b i * u y));rewrite ?zero;ring.
Qed.

Lemma recover z b x y : allowed z x -> near y (original b x) -> decode b y=x.
Proof.
  intros legal [i same]. apply read_square. exists i. intros j ne.
  unfold square. rewrite same by assumption. unfold original. cbn [pow].
  rewrite Rmult_1_r. apply sqrt_sqrt. exact (valid _ _ legal b j).
Qed.

Lemma both_near b c x : near (original b x) (original c x).
Proof. exists V. intros [j| |] neq;[reflexivity|reflexivity|contradiction]. Qed.

Lemma populated : inhabited Setting.
Proof.
  refine (inhabits {| allowed := fun x=>forall b i, 0<=word b x i |}).
  { exact (fun x h => h). }
  all: intros [] [[]| |]; cbv [word extra parity leftT rightT tiedT six];lra.
Qed.
Lemma common_packet :
  exists v, near v (original false leftT) /\ near v (original true rightT).
Proof.
  exists (fun i=>match i with data AB=>original true rightT i | _=>original false leftT i end).
  split.
  - exists (data AB). intros [[]| |] ne; first [reflexivity|contradiction].
  - exists U. intros [[]| |] ne; try reflexivity; try contradiction.
    unfold original. f_equal. cbv [word extra leftT rightT six]. lra.
Qed.

Lemma tie : original false tiedT=original true tiedT.
Proof.
  apply functional_extensionality. intros [[]| |];try reflexivity.
  unfold original. f_equal. cbv [word extra tiedT six]. lra.
Qed.
Lemma differs : original false leftT<>original true leftT.
Proof.
  intro eq. pose proof (f_equal (fun p:Packet=>p V) eq) as e. cbn in e.
  unfold original in e. pose proof (f_equal (fun x:R=>x*x) e) as same.
  cbv beta in same. rewrite !sqrt_sqrt in same; cbv [word extra leftT six] in *;lra.
Qed.

Definition tag (b:bool) (_:Table) (_:Packet) : Bits := fun _=>b.

Theorem table_law : TableLaw.
Proof.
  intro z. split.
  - exists tag,(fun t p=>decode (t O) p).
    intros b x p t ok [[s near1]|[-> flip1]].
    + cbn. rewrite (s O ltac:(cbv;lia)). apply (recover z);assumption.
    + apply (recover z); [assumption|apply both_near].
  - intros n [send [read good]].
    destruct n; [|unfold one;lia]. exfalso.
    destruct common_packet as [w [l r]].
    assert (same0:forall a b,same O a b) by (intros a b i bad;lia).
    pose proof (good false leftT w (fun _=>false) (leftOK z) (or_introl (conj (same0 _ _) l))) as u.
    pose proof (good true rightT w (fun _=>false) (rightOK z) (or_introl (conj (same0 _ _) r))) as v.
    assert (p:leftT=rightT) by congruence.
    pose proof (f_equal (fun x:Table=>x AB) p). cbv [leftT rightT six] in H. lra.
Qed.

Theorem packet_law : PacketLaw.
Proof.
  intro z. split.
  - exists tag,(fun t p=> if Bool.eqb (t O) (t 1%nat)
                 then original (t O) (decode (t O) p) else p).
    intros b x p t ok [[s m]|[-> f]]; cbn [two Nat.ltb].
    + change ((if Bool.eqb (t O) (t 1%nat) then original (t O) (decode (t O) p) else p)=original b x).
      rewrite (s O ltac:(cbv;lia)), (s 1%nat ltac:(cbv;lia)).
      unfold tag. rewrite Bool.eqb_reflx, (recover _ _ _ _ ok m). reflexivity.
    + change ((if Bool.eqb (t O) (t 1%nat) then original (t O) (decode (t O) (original b x))
               else original b x)=original b x).
      destruct (Bool.eqb (t O) (t 1%nat)) eqn:e; [|reflexivity].
      apply Bool.eqb_prop in e.
      assert (eq:t O=b).
      { destruct (Bool.bool_dec (t O) b) as [eq|ne]; [assumption|].
        exfalso. apply (Nat.neq_0_succ 0).
        apply (f O 1%nat); unfold tag,two;first [congruence|lia]. }
      rewrite eq,(recover _ _ _ _ ok (both_near b b x)). reflexivity.
  - intros n [send [read good]].
    destruct (Nat.le_gt_cases two n) as [ge|lt]; [assumption|]. exfalso.
    set (a:=send false leftT (original false leftT)).
    assert (fl:forall b, flip n a b) by (intros b i j u v _ _;unfold two in *;lia).
    assert (s:same n a a) by (intros i _;reflexivity).
    pose proof (good false leftT _ a (leftOK z)
       (or_introl (conj s (both_near true false leftT)))) as u.
    pose proof (good true leftT _ a (leftOK z) (or_intror (conj eq_refl (fl _)))) as v.
    apply differs. congruence.
Qed.

Definition maj (t:Bits) :=
 if Bool.eqb (t O) (t 1%nat) then t O else t 2%nat.
Lemma correct_three t b : flip three t (fun _=>b) -> maj t=b.
Proof.
  intro f. unfold maj.
  pose proof (f O 1%nat ltac:(cbv;lia) ltac:(cbv;lia)) as a.
  pose proof (f O 2%nat ltac:(cbv;lia) ltac:(cbv;lia)) as c.
  pose proof (f 1%nat 2%nat ltac:(cbv;lia) ltac:(cbv;lia)) as d.
  destruct b, (t O), (t 1%nat),(t 2%nat); cbn in *; intuition congruence.
Qed.

Lemma anyThree z {A:Type} (ask:bool->Table->Packet->A) : enough z ask three.
Proof.
  exists tag,(fun t p=>let b:=maj t in let x:=decode b p in ask b x (original b x)).
  intros b x p t ok delivered.
  change (ask (maj t) (decode (maj t) p) (original (maj t) (decode (maj t) p))=ask b x (original b x)).
  assert (f:flip three t (fun _=>b)).
  { destruct delivered as [[s _]|[_ f]]; [|exact f].
    intros i j il jl ne other. exfalso. exact (ne (s i il)). }
  rewrite (correct_three t b f). destruct delivered as [[_ near1]|[eq _]].
  - rewrite (recover _ _ _ _ ok near1). reflexivity.
  - rewrite eq,(recover _ _ _ _ ok (both_near b b x)). reflexivity.
Qed.

Theorem protocol_law : ProtocolLaw.
Proof.
  intro z. split; [apply anyThree|].
  intros n [write [read good]]. destruct (Nat.le_gt_cases three n) as [le|bad];[assumption|].
  set (a:=write false tiedT (original false tiedT)).
  set (c:=write true tiedT (original true tiedT)).
  set (t:=fun i:nat => match i with O=>a O|_=>c i end).
  assert (f:flip n t a).
  { intros i j ix jx ne diff. assert (i<>O) by (intro e;subst i;apply ne;reflexivity).
    assert (j<>O) by (intro e;subst j;apply diff;reflexivity). unfold three in bad. lia. }
  assert (g:flip n t c).
  { intros [|i] [|j] _ _ ne diff; first [reflexivity|exfalso;apply ne;reflexivity|exfalso;apply diff;reflexivity]. }
  pose proof (good false tiedT _ t (tiedOK z) (or_intror (conj eq_refl f))) as l.
  pose proof (good true tiedT _ t (tiedOK z) (or_intror (conj eq_refl g))) as r.
  rewrite tie in l. congruence.
Qed.

Theorem full_law : FullLaw.
Proof.
  intro z. split; [apply anyThree|].
  intros n [write [read good]]. apply (proj2 (protocol_law z) n).
  exists write,(fun t p=>fst (fst (read t p))).
  intros b x v t ok h. rewrite (good b x v t ok h). reflexivity.
Qed.

Theorem anchor_law : AnchorLaw.
Proof.
  intro z. split.
  - intros x ok b. split; [exact (valid z x ok b)|reflexivity].
  - exact (conj (leftOK z) (conj (rightOK z) (tiedOK z))).
Qed.
