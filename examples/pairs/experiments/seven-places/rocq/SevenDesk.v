(* Work over the integers after clearing a common denominator.
   A row absorbs the signs in AB-AC-AD-BC-BD+CD+P. *)
From Stdlib Require Import ZArith Lia Bool.
Open Scope Z_scope.

Inductive site := ab | ac | ad | bc | bd | cd | p.
Definition eqSite (x y:site) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition row := site -> Z.
Definition vec (a b c d e f g:Z) : row := fun s=>
  match s with ab=>a | ac=>b | ad=>c | bc=>d | bd=>e | cd=>f | p=>g end.
Definition packet a b c d e f g := vec a (-b) (-c) (-d) (-e) f g.
Definition total (x:row) := x ab+x ac+x ad+x bc+x bd+x cd+x p.
Definition mark a b c d := vec (a*b) (-(a*c)) (-(a*d)) (-(b*c)) (-(b*d)) (c*d) 0.
Definition protocol (b:bool) := if b then mark 1 7 (-3) (-5) else mark 1 2 (-4) 1.
Definition read (g x:row) := -total (fun i=>g i*x i).
Definition bump (x:row) i d : row := fun j=>x j + if eqSite j i then d else 0.
Definition same (x y:row) := forall i,x i=y i.
Definition away (x y:row) i := forall j,j<>i -> x j=y j.
Definition geometry (x y:row) := away x y p.
Definition possible x q b y :=
   total y=0 /\ (same x y \/ (q=read (protocol b) y /\ exists i, away x y i)).
Definition apart (g:row) := forall i j,g i=g j -> i=j.

Lemma same_total x y (e:same x y) : total x=total y.
Proof. unfold total;now rewrite !e. Qed.
Lemma same_read g x y (e:same x y) : read g x=read g y.
Proof. unfold read,total;now rewrite !e. Qed.

Theorem add_one x i d : total (bump x i d)=total x+d.
Proof. destruct i;unfold total,bump;cbv beta iota delta [eqSite site_rec site_rect];ring. Qed.
Theorem price g x i d : read g (bump x i d)=read g x - d*g i.
Proof. destruct i;unfold read,total,bump;cbv beta iota delta [eqSite site_rec site_rect];ring. Qed.

Lemma fixed x y i (h:away x y i) : same y (bump x i (y i-x i)).
Proof.
  intro j. unfold bump. destruct (eqSite j i) as [->|n];[lia|rewrite (h _ n);lia].
Qed.

Theorem restore x q b y (ok:possible x q b y) :
    exists i,same y (bump x i (-total x)) /\ (total x<>0 -> q=read (protocol b) y).
Proof.
  destruct ok as [bal [h|[a [i e]]]].
  - pose proof (same_total _ _ h).
    exists p;split;[|lia]. intro j;unfold bump. pose proof (h j). destruct (eqSite j p);lia.
  - pose proof (fixed _ _ i e) as hi. pose proof (same_total _ _ hi).
    rewrite add_one in H. replace (y i-x i) with (-total x) in hi by lia.
    exists i;auto.
Qed.

Theorem match_check x q b c y z g (uniq:apart g) (a:possible x q b y)
    (h:possible x q c z) (e:total x<>0 -> read g y=read g z) : same y z.
Proof.
  destruct (restore _ _ _ _ a) as [i [yi _]]. destruct (restore _ _ _ _ h) as [j [zj _]].
  intro u. rewrite yi,zj.
  destruct (Z.eq_dec (total x) 0) as [zero|nz].
  - unfold bump. rewrite zero. destruct (eqSite u i),(eqSite u j);lia.
  - specialize (e nz). rewrite (same_read g _ _ yi),(same_read g _ _ zj),!price in e.
    assert (equal:g i=g j) by nia. now rewrite (uniq i j equal).
Qed.

Theorem designs b : apart (protocol b).
Proof. intros i j. destruct b,i,j;vm_compute;congruence. Qed.

Theorem unique x q b y z (a:possible x q b y) (h:possible x q b z) : same y z.
Proof.
  destruct (restore _ _ _ _ a) as [i [_ l]]. destruct (restore _ _ _ _ h) as [j [_ r]].
  apply (match_check _ _ _ _ _ _ _ (designs b) a h). intros n. now rewrite <-(l n),<-(r n).
Qed.

Theorem agreement y z (a:total y=0) (h:total z=0) (e:geometry y z) : same y z.
Proof.
  pose proof (fixed _ _ p e) as f. pose proof (same_total _ _ f).
  rewrite add_one in H. intro j. rewrite f. unfold bump. destruct (eqSite j p);lia.
Qed.
