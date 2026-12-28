From Stdlib Require Import Arith Bool Lia.
Require Import Normalize Crossings Shapes Price Receipts Even Triangle.
Definition Report := Triangle.Rel bool.
Definition agrees p q r (g:Bits):=
 Triangle.Rule p (g 0) /\ Triangle.Rule q (g 1) /\ Triangle.Rule r (g 2).
Definition failure p q r := Triangle.Local bool p q r /\ ~Triangle.Fits bool p q r.
Definition priced p q r := exists g,agrees p q r g /\ prefixBit g 3=true /\
 forall k,(repairable 3 g allOpen k <-> 3<=k).
Theorem triangle_price p q r : failure p q r <-> priced p q r.
Proof.
 assert (E:forall g,prefixBit g 3=xorb (xorb (g 0) (g 1)) (g 2)).
 { intro g. cbn [prefixBit]. destruct (g 0);reflexivity. }
 split.
 - intro B. destruct (proj1 (Triangle.obstruction_law p q r) B) as [x [y [z [U [V [W O]]]]]].
   set (g:=fun j:nat=>if j=?0 then x else if j=?1 then y else z).
   assert (H:prefixBit g 3=true) by (rewrite E;exact O).
   exists g. split;[exact (conj U (conj V W))|].
   split;[auto|]. intro k. apply three;auto.
 - intros [g [[P [Q R]] [O _]]]. apply (proj2 (Triangle.obstruction_law p q r)).
   rewrite E in O. exists (g 0),(g 1),(g 2). exact (conj P (conj Q (conj R O))).
Qed.
Definition singleOnly n (s:Stock) j u:=
 j<n /\ s j u=true /\ forall i,i<n -> forall x,s i x=true -> i=j /\ x=u.
Theorem rigid n s j u : singleOnly n s j u ->
 seated n s /\ (forall w,Walk n true s w -> forall i,i<=n -> w i=jump j u i) /\ ~ full n true s.
Proof.
 intros [J [U D]]. split;[exists (jump j u);apply single;auto|]. split.
 - intros w [E T] i I.
   assert (B:w 0<>w n) by (rewrite E;destruct (w 0);discriminate).
   destruct (exit_at n s w 0 n T ltac:(lia) ltac:(lia) B) as [a [_ [A X]]].
   pose proof (proj2 (D a A _ X)) as F. assert (G:w n=negb u) by (rewrite E,F;destruct u;auto).
   unfold jump. destruct (Nat.leb_spec i j).
   + destruct (Bool.bool_dec (w i) u);[auto|].
     destruct (exit_at n s w 0 i T ltac:(lia) I ltac:(congruence)) as [b [_ [L Z1]]].
     specialize (D b ltac:(lia) _ Z1);lia.
   + destruct (Bool.bool_dec (w i) (negb u));[auto|].
     destruct (exit_at n s w i n T I ltac:(lia) ltac:(congruence)) as [b [L [R X1]]].
     specialize (D b R _ X1);lia.
 - intro H. apply full_iff in H.
   destruct (H j J u) as [i [I [[L X]|[L X]]]];specialize (D i I _ X);lia.
Qed.
