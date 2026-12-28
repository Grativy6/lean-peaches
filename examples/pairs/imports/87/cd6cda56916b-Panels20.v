(* Lists are fixed before the reading. Repetition is allowed. *)
From Stdlib Require Import Arith List Bool PeanoNat ZArith Lia.
Require Import PolynomialRows SplitRows FitWord Cells20 RowCharge Witness20.
Import ListNotations.
Open Scope Z_scope.

Definition Panel := list nat.
Definition digit (x:Z) i := Z.testbit x (Z.of_nat i).
Definition equal (l:Panel) (x y:Z) := forall i,In i l -> digit x i=digit y i.
Definition target d := Nat.max 8 (d-1).
Definition good d N l :=
  forall x y,N<=x -> N<=y -> pass d x -> pass d y ->
   equal l (word x) (word y) -> close (target d) x y.
Definition sufficient d N b := exists l,(length l<=b)%nat /\ good d N l.
Definition first : Panel := seq 0 7.
Definition middle : Panel := seq 1 6.
Definition five : Panel := [0%nat;9%nat;11%nat;13%nat;14%nat].

Definition check d x := Z.eqb (P x mod bits (bill d)) 0.
Lemma check_ok d x : check d x=true <-> pass d x.
Proof. unfold check,pass. rewrite Z.eqb_eq,Z.mod_divide by apply nonzero;easy. Qed.
Definition rank (d:nat) := (4+d)%nat.
Definition extend (b:Z) (xs:list Z) := xs++map (fun x=>x+b) xs.
Fixpoint rows (u:nat) :=
  match u with
  | O=>filter (check 6) (map Z.of_nat (seq 0 1024))
  | S j=>filter (check (S (6+j))) (extend (bits (rank (6+j))) (rows j))
  end.
Lemma passes d x : (4<=d)%nat -> pass d x -> check d (x mod bits (rank d))=true.
Proof.
  intros D P. apply check_ok. exact (proj1 (clock _ _ _ D (point _ x)) P).
Qed.
Lemma lift_step x k :
   x mod bits (S k) = x mod bits k \/ x mod bits (S k)=x mod bits k+bits k.
Proof.
  pose proof (Z.mod_pos_bound x _ (positive (S k))) as X.
  pose proof (Z.mod_pos_bound x _ (positive k)) as Y.
  destruct (reduce k (S k) _ _ ltac:(lia) (point _ x)) as [z E].
  pose proof (Z.div_mod x _ (nonzero k)) as A.
  rewrite twice in X,E|-*.
  set (b:=bits k) in *. set (t:=x mod (2*b)) in *. set (r:=x mod b) in *.
  assert (M:t=r+b*(x/b-z)) by nia.
  pose proof (positive k). fold b in H.
  assert (0<=x/b-z<=1) by nia.
  destruct (Z.eq_dec (x/b-z) 0) as [F|F];[left;rewrite M,F;ring|].
  right. replace (x/b-z) with 1 in M by lia. rewrite M;ring.
Qed.
Local Opaque check P pass.
Lemma hits u x : pass (6+u) x -> In (x mod bits (rank (6+u))) (rows u).
Proof.
  induction u;intro P.
  - cbn [rows]. rewrite filter_In. split;[|apply passes;[lia|exact P]].
    set (y:=x mod bits (rank (6+0))).
    rewrite in_map_iff. exists (Z.to_nat y).
    assert (L:0<=y<1024) by apply (Z.mod_pos_bound x 1024 ltac:(lia)).
    split;[lia|apply in_seq;lia].
  - rewrite Nat.add_succ_r in P|-*. cbn [rows]. rewrite filter_In.
    split;[|apply passes;[lia|easy]].
    specialize (IHu (relax (6+u) (S (6+u)) x ltac:(lia) P)).
    unfold extend. rewrite in_app_iff.
    change (In (x mod bits (S (rank (6+u)))) (rows u) \/
       In (x mod bits (S (rank (6+u)))) (map (fun a=>a+bits (rank (6+u))) (rows u))).
    destruct (lift_step x (rank (6+u))) as [-> | ->];[auto|].
    right. rewrite in_map_iff. exists (x mod bits (rank (6+u)));easy.
Qed.

Definition view (l:Panel) x := map (digit x) l.
Definition table l u := map (fun x=>(view l (word x),x mod bits 8)) (rows u).
Definition tag_ok (x y:list bool*Z) :=
    if list_eq_dec Bool.bool_dec (fst x) (fst y) then Z.eqb (snd x) (snd y) else true.
Definition unique (xs:list (list bool*Z)) :=
    forallb (fun x=>forallb (tag_ok x) xs) xs.
Definition tested l u :=
  (forallb (fun i=>Nat.ltb i (9+u)) l && unique (table l u))%bool.
Lemma view_same l x y : equal l x y -> view l x=view l y.
Proof. unfold view. intro E;apply map_ext_in;easy. Qed.
Lemma accurate l u : tested l u=true ->
  forall x y, In x (rows u) -> In y (rows u) ->
  equal l (word x) (word y) -> close 8 x y.
Proof.
  intros T x y X Y E. unfold tested in T. rewrite Bool.andb_true_iff in T. destruct T as [_ T].
  assert (I : forall z,In z (rows u)->In (view l (word z),z mod bits 8) (table l u)).
  { intros z H. unfold table. rewrite in_map_iff. exists z;easy. }
  unfold unique in T. rewrite forallb_forall in T. specialize (T _ (I _ X)).
  rewrite forallb_forall in T. specialize (T _ (I _ Y)).
  unfold tag_ok in T. cbn [fst snd] in T. apply mod_eq. rewrite (view_same _ _ _ E) in T.
  destruct (list_eq_dec _ _ _) as [C|C];[apply Z.eqb_eq;exact T|contradiction].
Qed.

Lemma bit_same L x y i : obs L x=obs L y -> (i<L)%nat -> digit (word x) i=digit (word y) i.
Proof.
  intros T L'. unfold obs,bits in T. unfold digit.
  rewrite <-(Z.mod_pow2_bits_low (word x) (Z.of_nat L) (Z.of_nat i) ltac:(lia)),T,Z.mod_pow2_bits_low by lia;easy.
Qed.
Lemma saves d l u x y : tested l u=true -> (6+u<=d)%nat ->
  pass d x -> pass d y -> equal l (word x) (word y) -> close 8 x y.
Proof.
  intros T D X Y E. pose proof (hits u x (relax _ _ _ D X)) as F.
  pose proof (hits u y (relax _ _ _ D Y)) as G.
  set (k:=rank (6+u)%nat).
  assert (K:(8<=k)%nat) by (unfold k,rank;lia).
  pose proof (reduce 8 k _ _ K (point k x)) as A. pose proof (reduce 8 k _ _ K (point k y)) as B.
  apply (chain _ _ _ _ A).
  apply (chain _ _ (y mod bits k));[|apply turn;exact B].
  apply (accurate _ _ T _ _ F G).
  intros i I. unfold tested in T. rewrite Bool.andb_true_iff,forallb_forall in T.
  pose proof (proj1 T _ I) as M. apply Nat.ltb_lt in M.
  assert (V:forall z,digit (word z) i=digit (word (z mod bits k)) i).
  { intro z. apply (bit_same (9+u)%nat);[|easy]. apply congruent. exact (point k z). }
  rewrite <-!V. exact (E i I).
Qed.
Theorem ready d l u N : tested l u=true -> (6+u<=d)%nat -> good d N l.
Proof.
  intros T H x y _ _ X Y E. pose proof (saves _ _ _ _ _ T H X Y E) as C.
  unfold target. destruct (Nat.max_spec 8 (d-1)) as [[_ ->]|[_ ->]];
    [apply (locked _ _ _ X Y C)|exact C].
Qed.
