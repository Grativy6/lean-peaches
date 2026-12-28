(* Room A. Independent layout model for the fixed track with labels
   0 through 16. Joins are numbered 1 through 16 and join 0 is a
   sentinel. The reader already forces injectivity inside each block. *)
From Stdlib Require Import Arith PeanoNat Lia List.
Definition Plan := nat->nat.
Definition tag (s:Plan) i := if i=?0 then 0 else s i mod 17.
Definition valid s := forall i j,i<j -> j<=16 -> tag s i<>tag s j.
Definition legal s := forall i,1<=i<16 -> tag s i<>tag s (S i).
Definition layout (s:Plan) N (A:nat->nat->nat) :=
  (forall i,i<=16->forall a,a<17-> A i a mod 17=a /\ A i a<N) /\
  forall i,i<16 ->
    let x:=tag s (S i) in
    (forall a,a<17 -> A i a<=A i x) /\
    (forall a,a<17 -> A i x<=A (S i) a) /\ A (S i) x=A i x.
Definition accepts s N := exists A,layout s N A.
Definition align p a :=
  if p mod 17<=?a then p-p mod 17+a else p-p mod 17+17+a.
Fixpoint start s i :=
  match i with O=>0 | S j=>align (start s j+16) (tag s (S j)) end.
Definition price s := start s 16+17.

Lemma good s i : tag s i<17.
Proof. unfold tag. destruct (i=?0);[lia|apply Nat.mod_upper_bound;lia]. Qed.
Lemma allowed s (V:valid s) : legal s.
Proof. intros i H. apply V;lia. Qed.

Lemma address p a (A:a<17) :
  p<=align p a<=p+16 /\ align p a mod 17=a.
Proof.
  pose proof (Nat.mod_upper_bound p 17 ltac:(lia)).
  pose proof (Nat.div_mod p 17 ltac:(lia)).
  unfold align. destruct (Nat.leb_spec (p mod 17) a);split;try lia;symmetry.
  - apply (Nat.mod_unique _ _ (p/17));lia.
  - apply (Nat.mod_unique _ _ (p/17+1));lia.
Qed.
Lemma identical p x y :
    p<=x<=p+16 -> p<=y<=p+16 -> x mod 17=y mod 17 -> x=y.
Proof.
  pose proof (Nat.div_mod x 17 ltac:(lia)).
  pose proof (Nat.div_mod y 17 ltac:(lia)). lia.
Qed.
Lemma nearest p x : p<=x -> align p (x mod 17)<=x.
Proof.
  intro L. destruct (address p (x mod 17) (Nat.mod_upper_bound x 17 ltac:(lia))) as [B R].
  destruct (le_dec x (p+16)).
  - pose proof (identical p _ _ B ltac:(exact (conj L l)) R);lia.
  - lia.
Qed.
Lemma gap s i : start s i+16<=start s (S i)<=start s i+32.
Proof. pose proof (proj1 (address (start s i+16) _ (good s (S i)))). cbn [start];lia. Qed.
Lemma label s i : start s i mod 17=tag s i.
Proof.
  destruct i as [|i];[reflexivity|]. exact (proj2 (address (start s i+16) _ (good s (S i)))).
Qed.

(* The residue of p+16 cannot occur earlier in the block. *)
Lemma last p (f:nat->nat) :
    (forall a,a<17->f a mod 17=a) ->
    (forall a,a<17->p<=f a) ->
    p+16<=f ((p+16) mod 17).
Proof.
  intros H L. set (a:=(p+16) mod 17). assert (A:a<17) by (unfold a;apply Nat.mod_upper_bound;lia).
  specialize (H a A). specialize (L a A).
  destruct (le_dec (f a) (p+16)) as [B|B];[|lia].
  pose proof (identical p (f a) (p+16) (conj L B) ltac:(lia) H). lia.
Qed.
Lemma floor s N A (R:layout s N A) :
    forall i,i<=16 -> forall a,a<17 -> start s i<=A i a.
Proof.
  destruct R as [R E]. induction i as [|i ih];intros I a G;[cbn;lia|].
  destruct (E i I) as [T [B _]].
  set (x:=tag s (S i)).
  assert (Q:start s i+16<=A i x).
  { eapply Nat.le_trans;[apply (last (start s i) (A i))|apply T;apply Nat.mod_upper_bound;lia].
    - intros;apply R;lia.
    - apply ih;lia. }
  pose proof (nearest _ _ Q) as U.
  rewrite (proj1 (R i ltac:(lia) x (good _ _))) in U.
  exact (Nat.le_trans _ _ _ U (B _ G)).
Qed.

Definition slot s i a :=
  if ((i<?16) && (a=?tag s (S i)))%bool then start s (S i) else align (start s i) a.
Lemma below s i a (A:a<17) : start s i<=slot s i a.
Proof.
  unfold slot. destruct (_ && _)%bool;[pose proof (gap s i);lia|].
  pose proof (address (start s i) a A);lia.
Qed.
Lemma exit_site s i (L:i<16) : slot s i (tag s (S i))=start s (S i).
Proof. unfold slot. now rewrite (proj2 (Nat.ltb_lt _ _) L), Nat.eqb_refl. Qed.
Lemma ordered s i a (L:i<16) (A:a<17) : slot s i a<=start s (S i).
Proof.
  unfold slot. destruct (_ && _)%bool;[lia|].
  pose proof (gap s i). pose proof (address (start s i) a A);lia.
Qed.
Lemma advance_bound s i j (L:i<=j) : start s i+16*j<=start s j+16*i.
Proof.
  induction L;[lia|]. pose proof (gap s m);lia.
Qed.
(* Keep the sixteenth iterate symbolic when applying arithmetic tactics. *)
Local Opaque start.
Lemma realize s N (S0:legal s) (P:price s<=N) : layout s N (slot s).
Proof.
  unfold price in P. split.
  - intros i I a A. pose proof (advance_bound s _ _ I).
    destruct (address (start s i) a A) as [B R]. unfold slot.
    destruct ((i<?16) && (a=?tag s (S i)))%bool eqn:E;[|lia].
    apply Bool.andb_true_iff in E as [L V]. apply Nat.ltb_lt in L. apply Nat.eqb_eq in V.
    rewrite label. pose proof (advance_bound s (S i) 16 L);lia.
  - intros i I. cbn zeta. rewrite exit_site by assumption. split;[intros;now apply ordered|].
    split;[intros;now apply below|].
    unfold slot. destruct ((S i<?16) && _)%bool eqn:E.
    + apply Bool.andb_true_iff in E as [L V]. apply Nat.ltb_lt in L. apply Nat.eqb_eq in V.
      exact (False_ind _ (S0 (S i) ltac:(lia) V)).
    + rewrite <-label. pose proof (nearest (start s (S i)) _ (Nat.le_refl _)).
      pose proof (address (start s (S i)) _ (Nat.mod_upper_bound (start s (S i)) 17 ltac:(lia))). lia.
Qed.

Theorem optimum s N (L:legal s) : accepts s N <-> price s<=N.
Proof.
  split;[|intros P;exists (slot s);now apply realize].
  intros [A R]. pose proof (floor s N A R 16 (Nat.le_refl _)) as G.
  destruct R as [D _].
  set (a:=(start s 16+16) mod 17).
  assert (U:a<17) by (apply Nat.mod_upper_bound;lia).
  assert (H:start s 16+16<=A 16 a).
  { apply last;[intros;apply D;lia|exact G]. }
  pose proof (D 16 (Nat.le_refl _) a U). unfold price;lia.
Qed.
