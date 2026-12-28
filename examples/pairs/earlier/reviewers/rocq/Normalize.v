From Stdlib Require Import Arith Bool Lia.

Definition Bits:=nat->bool.
Definition Stock:=nat->bool->bool.
Definition allowed (g:Bits) (s:Stock) i x y := y=xorb x (g i) \/ s i x=true.
Definition Draw n g s (w:Bits) :=
 w n=w 0 /\ forall i,i<n -> allowed g s i (w i) (w (S i)).
Definition Supports n g s :=
 forall i,i<n -> forall x y,allowed g s i x y ->
 exists w,Draw n g s w /\ w i=x /\ w (S i)=y.

Fixpoint prefixBit (g:Bits) i :=
 match i with 0=>false|S j=>xorb (prefixBit g j) (g j) end.
Definition alter (g w:Bits) : Bits := fun i=>xorb (w i) (prefixBit g i).
Definition labels g (s:Stock) : Stock := fun i x=>s i (xorb x (prefixBit g i)).

Definition lets (s:Stock) i x y := y=x \/ s i x=true.
Definition Walk n p s (w:Bits) :=
 w n=xorb (w 0) p /\ forall i,i<n -> lets s i (w i) (w (S i)).
Definition full n p s :=
 forall i,i<n -> forall x y,lets s i x y ->
 exists w, Walk n p s w /\ w i=x /\ w (S i)=y.
Lemma twice x y : xorb (xorb x y) y=x.
Proof. destruct x,y;reflexivity. Qed.
Lemma undo g w i : alter g (alter g w) i=w i.
Proof. apply twice. Qed.
Lemma label_undo g s i x : labels g (labels g s) i x=s i x.
Proof. unfold labels;rewrite twice;auto. Qed.
Theorem line g s i x y : allowed g s i x y <->
 lets (labels g s) i (xorb x (prefixBit g i)) (xorb y (prefixBit g (S i))).
Proof.
 unfold allowed,lets,labels. rewrite twice. cbn [prefixBit].
 destruct x,y,(prefixBit g i),(g i);cbn;intuition congruence.
Qed.
Theorem switch n g s w : Draw n g s w <->
 Walk n (prefixBit g n) (labels g s) (alter g w).
Proof.
 unfold Walk,Draw,alter. cbn [prefixBit]. rewrite xorb_false_r.
 split;intros [E H];split.
 - rewrite E;auto.
 - intros i I. apply (proj1 (line g s i _ _)). apply H;auto.
 - apply (f_equal (fun z=>xorb z (prefixBit g n))) in E. rewrite !twice in E;auto.
 - intros i I. apply (proj2 (line g s i _ _)). apply H;auto.
Qed.
Theorem recode n g s : Supports n g s <-> full n (prefixBit g n) (labels g s).
Proof.
 split;intros H i I x y A.
 - pose proof (line g s i (xorb x (prefixBit g i)) (xorb y (prefixBit g (S i)))) as E.
   rewrite !twice in E. apply E in A.
   destruct (H i I _ _ A) as [w [W [U V]]].
   exists (alter g w). split; [apply switch;auto|]. unfold alter. rewrite U,V,!twice;auto.
 - apply line in A. destruct (H i I _ _ A) as [w [[W T] [U V]]].
   exists (alter g w). split.
   + apply switch. split;[rewrite !undo;auto|]. intros j J. rewrite !undo;auto.
   + unfold alter. rewrite U,V,!twice;auto.
Qed.
