From Stdlib Require Import Arith List Bool PeanoNat ZArith Lia.
Require Import PolynomialRows FitWord Cells20 RowCharge Witness20 Panels20 OuterBits
  DeepPairs Stair20 Twenty PermanentFit Nearest Trade20 ActualRows Feedback CarryReply.
Import ListNotations.
Open Scope nat_scope.
Local Opaque P pass word.

Definition padded d N W n :=
  exists x,N<=x /\ counts d x /\ x mod 256=n mod 256 /\ seen W x=seen (extent d) n.
Theorem padding d N W n :
  6<=d -> extent d<=W -> counts d n -> padded d N W n.
Proof.
  intros D U R. apply original in R. set (w:=extent d).
  assert (K:(0<=obs w (ob n)<bits W)%Z).
  { pose proof (Z.mod_pos_bound (word (ob n)) _ (positive w)).
    pose proof (Z.pow_le_mono_r 2 (Z.of_nat w) (Z.of_nat W) ltac:(lia) ltac:(unfold w;lia)).
    unfold obs,bits in *;lia. }
  destruct (any W (ob n) _ (ob N) K) as [z [Z [A B]]].
  assert (H:obs w z=obs w (ob n)).
  { rewrite <-(crop _ _ _ U),B. apply crop;unfold w;lia. }
  pose proof (proj1 (same_side w _ _ A) H) as E.
  pose proof (proj2 (clock d z (ob n) ltac:(lia) E) R) as Y.
  destruct (to_nat _ _ _ Z Y) as [L [T V]].
  exists (Z.to_nat z). split;[easy|split].
  - exact T.
  - split.
    + apply (congr _ _ 8). rewrite V. apply (reduce 8 (S w));[unfold w,extent;lia|easy].
    + unfold seen. rewrite V,B;easy.
Qed.

Theorem essential N l : reads 6 N l <-> incl first l.
Proof. rewrite panel. apply every_one. Qed.
Theorem six_rule d N l : 7<=d -> within l 7 -> length l<=6 ->
 (reads d N l <-> incl middle l).
Proof. intros. rewrite panel. apply nearest6;easy. Qed.
Theorem five_rule d N l : 17<=d -> within l 15 -> length l<=5 ->
 (reads d N l <-> incl five l).
Proof. intros. rewrite panel. apply nearest5;easy. Qed.

Definition agenda d N (t:Agenda) := forall x y,
 N<=x -> N<=y -> counts d x -> counts d y ->
 steps t (ob x)=steps t (ob y) -> x mod 2^target d=y mod 2^target d.
Definition adaptive d N b := exists t,length t<=b /\ agenda d N t.
Theorem adapt d N t : agenda d N t <-> directs d (ob N) (steps t).
Proof.
  split.
  - intros F x y X Y V W E.
    destruct (to_nat _ _ _ X V) as [I [P A]],(to_nat _ _ _ Y W) as [J [T C]].
    assert (H:steps t (ob (Z.to_nat x))=steps t (ob (Z.to_nat y))) by (rewrite A,C;easy).
    specialize (F _ _ I J P T H). apply congr in F;now rewrite A,C in F.
  - intros F x y X Y V W E. apply congr.
    exact (F _ _ (proj1 (Nat2Z.inj_le _ _) X) (proj1 (Nat2Z.inj_le _ _) Y)
      (proj1 (original _ _) V) (proj1 (original _ _) W) E).
Qed.
Theorem feedback_price d N b : 6<=d -> (adaptive d N b <-> 5<=b).
Proof.
  intro H. rewrite <-(optimum d (ob N) b H).
  split;intros [t [L T]];exists t;split;[easy|apply adapt;easy|easy|apply adapt;easy].
Qed.

Open Scope Z_scope.
Definition initial := addresses ++ [82;137;169;210].
Definition startRows := [517;6;7;8;9;10;11;12;13;14;15;16;17;18;19;20;41;99;146;196;82;137;169;210].
Lemma initial_six :
   forallb (fun x=>existsb (Z.eqb (x mod bits 8)) initial) (rows 0)=true /\
   map (fun x=>x mod bits 8) startRows=initial /\ forallb (check 6) startRows=true.
Proof. vm_compute;auto. Qed.
Definition starts a := In (ob a) initial.
Theorem exactly6 N a : lasts 6 N a <-> starts a.
Proof.
  destruct initial_six as [X [K Y]]. rewrite forallb_forall in X,Y.
  split.
  - intros [x [_ [H <-]]]. apply original in H.
    specialize (X _ (hits 0 _ H)). apply existsb_exists in X as [y [J E]].
    apply Z.eqb_eq in E. unfold starts. rewrite low_byte.
    pose proof (reduce 8 10 _ _ ltac:(lia) (point 10 (ob x))) as U.
    apply mod_eq in U. change ((ob x mod bits 10) mod bits 8=y) in E. rewrite U,E;easy.
  - intro A. unfold starts in A. rewrite <-K,in_map_iff in A. destruct A as [y [E J]].
    pose proof (proj1 (check_ok _ _) (Y _ J)) as H.
    set (z:=y+bits 10*(Z.max 0 (ob N-y))).
    assert (M:ob N<=z) by (change (ob N<=y+1024*Z.max 0 (ob N-y));lia).
    assert (Q:close 10 z y) by (exists (Z.max 0 (ob N-y));unfold z;ring).
    pose proof (proj2 (clock 6 z y ltac:(lia) Q) H) as T.
    destruct (to_nat _ _ _ M T) as [I [G V]].
    exists (Z.to_nat z). split;[exact I|split;[exact G|]].
    apply Nat2Z.inj. change (ob ((Z.to_nat z) mod 256)=ob a)%nat.
    rewrite low_byte,V. apply (reduce 8 10 _ _ ltac:(lia)) in Q.
    apply mod_eq in Q. now rewrite Q.
Qed.

Local Open Scope nat_scope.
Lemma distinct : NoDup addresses /\ length addresses=20 /\
                 NoDup initial /\ length initial=24.
Proof.
  refine (conj (proj1 compact) (conj eq_refl (conj _ eq_refl))).
  unfold initial,addresses. cbn [app]. repeat (constructor;[cbn;intuition discriminate|]);constructor.
Qed.
Lemma seven d N : 6<=d -> reads d N first.
Proof. intro H. exact (proj2 (panel _ _ _) (all_seven _ _ H)). Qed.
Lemma six d N : 7<=d -> reads d N middle.
Proof. intro H. exact (proj2 (panel _ _ _) (all_six _ _ H)). Qed.
Lemma small d N : 17<=d -> reads d N five.
Proof. intro H. exact (proj2 (panel _ _ _) (all_five _ _ H)). Qed.
Lemma dynamic d N : 6<=d -> agenda d N q5.
Proof. intro H;apply adapt;apply directed;easy. Qed.
Lemma last d N : 7<=d -> agenda d N wait.
Proof. intro H;apply adapt;apply one_reply;easy. Qed.
Lemma split_round d N : 6<=d -> agenda d N q6.
Proof. intro H;apply adapt;apply two_round;easy. Qed.
