(* Compare the observations on the original two starts and the two
   representatives differing at bit 138. The domain is explicit. *)
From Stdlib Require Import Arith ZArith Lia List Bool.
Require Import PolynomialRows.
Import ListNotations.
Open Scope bool_scope.
Open Scope Z_scope.

Definition ref : Z := 862346668373792835760175.
Definition zero : Z := 9985152333594297462852007050927693361199.
Definition first : Z := 97097438265354544109475906553460355493935.
Definition fifth : Z := 445546581992395530695971504563591004024879.
Definition marks : list nat := [85%nat;86%nat;87%nat;88%nat;93%nat;94%nat;97%nat;99%nat;102%nat;104%nat;105%nat;109%nat;110%nat;113%nat;114%nat;115%nat;116%nat;117%nat;118%nat;119%nat;120%nat;121%nat;122%nat;124%nat;126%nat;128%nat;130%nat;131%nat;132%nat].
Definition read (x:Z) i := Z.testbit x (Z.of_nat i).

Definition code a b c d i :=
 let x:=read a i in let y:=read b i in let z:=read c i in let w:=read d i in
 let col:=existsb (Nat.eqb i) marks in let last:=Nat.eqb i 138 in
 Bool.eqb (xorb x y) col && Bool.eqb (xorb z w) last &&
 (negb col || xorb x z) && (negb last || xorb y w).
Lemma high x i : 0<=x<bits 139 -> (139<=i)%nat -> read x i=false.
Proof.
  intros H L. unfold read;apply Z.testbit_false;[lia|].
  rewrite Z.div_small;[reflexivity|]. split;[lia|].
  eapply Z.lt_le_trans;[exact (proj2 H)|]. unfold bits;apply Z.pow_le_mono_r;lia.
Qed.
Lemma diagram i : code ref zero first fifth i=true.
Proof.
  assert (C:forallb (code ref zero first fifth) (seq 0 139)=true).
  { vm_compute;reflexivity. }
  rewrite forallb_forall in C.
  destruct (lt_dec i 139) as [L|L];[apply C,in_seq;lia|].
  assert (N:existsb (Nat.eqb i) marks=false).
  { destruct (existsb _ _) eqn:E;[|reflexivity].
    apply existsb_exists in E as [x [X M]];apply Nat.eqb_eq in M.
    assert (A:forallb (fun j=>Nat.ltb j 139) marks=true) by (vm_compute;reflexivity).
    rewrite forallb_forall in A. specialize (A _ X);apply Nat.ltb_lt in A;lia. }
  unfold code;rewrite N,(proj2 (Nat.eqb_neq i 138) ltac:(lia)).
  rewrite !high by (try lia;vm_compute;split;discriminate || reflexivity).
  reflexivity.
Qed.

Lemma diff i :
 (In i marks <-> read ref i<>read zero i) /\
 (i=138%nat <-> read first i<>read fifth i) /\
 (In i marks -> read ref i<>read first i) /\
 (i=138%nat -> read zero i<>read fifth i).
Proof.
  pose proof (diagram i) as D. unfold code in D.
  assert (A:(existsb (Nat.eqb i) marks=true <-> In i marks)).
  { rewrite existsb_exists;split.
    - intros [x [M E]];apply Nat.eqb_eq in E;now subst.
    - intro M;exists i;split;[assumption|apply Nat.eqb_refl]. }
  rewrite <-A,<-Nat.eqb_eq.
  destruct (read ref i),(read zero i),(read first i),(read fifth i),
    (existsb _ _),(Nat.eqb i 138);simpl in D;try discriminate;intuition congruence.
Qed.

Definition observes (x:nat) (i:nat) := read (Z.of_nat x) i.
Definition agree (take:nat->bool) x y :=
    forall i,take i=true -> observes x i=observes y i.
Definition four a b c d (s:nat) := s=a \/ s=b \/ s=c \/ s=d.
Definition decides a b c d (F:nat->Prop) take :=
    forall x y,four a b c d x -> four a b c d y -> agree take x y ->
         (F x <-> F y).
Definition adequate (take:nat->bool) :=
   take 138%nat=true /\ exists j, In j marks /\ take j=true.

Lemma need a b c d (F:nat->Prop) take :
    Z.of_nat a=ref -> Z.of_nat b=zero -> Z.of_nat c=first -> Z.of_nat d=fifth ->
    F a -> ~F b -> ~F c -> F d ->
    decides a b c d F take -> adequate take.
Proof.
  intros A B C D U V W T Q;split.
  - destruct (take 138%nat) eqn:E;[reflexivity|].
    exfalso;apply W;assert (F0:agree take c d -> (F c <-> F d)) by (apply Q;unfold four;tauto).
    enough (P:agree take c d) by (apply (proj2 (F0 P)),T).
    intros i H;unfold observes;rewrite C,D.
    destruct (Bool.bool_dec (read first i) (read fifth i)) as [G|G];[exact G|].
    apply (proj1 (proj2 (diff i))) in G;subst i;congruence.
  - destruct (existsb take marks) eqn:L;[apply existsb_exists,L|].
    exfalso;apply V;assert (F0:agree take a b -> (F a <-> F b)) by (apply Q;unfold four;tauto).
    enough (P:agree take a b) by (apply (proj1 (F0 P)),U).
    intros i H;unfold observes;rewrite A,B.
    destruct (Bool.bool_dec (read ref i) (read zero i)) as [G|G];[exact G|].
    apply (proj1 (diff i)) in G.
    assert (M:existsb take marks=true) by (apply existsb_exists;now exists i).
    congruence.
Qed.

Lemma enough a b c d (F:nat->Prop) take :
    Z.of_nat a=ref -> Z.of_nat b=zero -> Z.of_nat c=first -> Z.of_nat d=fifth ->
    F a -> ~F b -> ~F c -> F d ->
    adequate take -> decides a b c d F take.
Proof.
  intros A B C D U V W T [H [i [M N]]] x y X Y P.
  specialize (P i N) as I. specialize (P 138%nat H).
  destruct (diff i) as [J [_ [K _]]]. apply J in M as R.
  specialize (K M).
  destruct (diff 138%nat) as [_ [G [_ L]]].
  specialize (L eq_refl). pose proof (proj1 G eq_refl) as M0.
  assert (H1:observes a i<>observes b i) by (unfold observes;now rewrite A,B).
  assert (H2:observes a i<>observes c i) by (unfold observes;now rewrite A,C).
  assert (H3:observes b 138%nat<>observes d 138%nat) by (unfold observes;now rewrite B,D).
  assert (H4:observes c 138%nat<>observes d 138%nat) by (unfold observes;now rewrite C,D).
  clear - X Y U V W T I P H1 H2 H3 H4.
  destruct X as [->|[->|[->| ->]]],Y as [->|[->|[->| ->]]];split;intro;congruence.
Qed.
