From Stdlib Require Import Arith Bool List Lia Setoid.
Require Import Readers.
Import ListNotations.

Record Labels := {
  V : Type;
  eqV : forall a b:V, {a=b}+{a<>b};
  names : list V;
  once : NoDup names;
  every : forall v, In v names
}.

Section Geometry.
Variable L : Labels.
Definition neighbours (E:V L->V L->bool) x := filter (E x) (names L).

Inductive route (E:V L->V L->bool) : V L->V L->nat->Prop :=
| zero : forall x, route E x x 0
| more : forall x y z d,E x y=true -> route E y z d -> route E x z (S d).

Record Graph := {
  adj : V L -> V L -> bool;
  dist : V L -> V L -> nat;
  mu : nat;
  simple : forall x, adj x x=false;
  sym : forall x y,adj x y=adj y x;
  big : 2<length (names L);
  walk : forall x y, route adj x y (dist x y);
  shortest : forall x y d, route adj x y d -> dist x y <= d;
  low : forall x,mu<=length (neighbours adj x);
  attained : exists x,length (neighbours adj x)=mu;
  cap : forall x,length (neighbours adj x)<=3
}.

Definition near g := neighbours (adj g).
Definition deg g v := length (near g v).
Lemma step g x y : In y (near g x) <-> adj g x y=true.
Proof.
 unfold near, neighbours. rewrite filter_In. split; [tauto|intuition;apply every].
Qed.

Lemma nonempty (g:Graph) x : 1<=deg g x.
Proof.
 assert (other:exists y:V L,x<>y).
 { pose proof (big g) as n. pose proof (once L) as a.
   destruct (names L) as [|u [|v xs]]; cbn in n; try lia.
   destruct (eqV L x u) as [->|h]; [exists v|exists u; auto].
   inversion a as [|? ? h]; subst. intro eq. apply h. cbn; auto. }
 destruct other as [y ne]. pose proof (walk g x y) as p.
 inversion p as [|x' w y' d e t]; subst; [contradiction|].
 apply (step g x w) in e. unfold deg. destruct (near g x); cbn in *; [contradiction|lia].
Qed.

Definition entry := (V L * (nat * list (V L)))%type.
Definition lists := V L -> list (V L).
Fixpoint lookup (row:list entry) (x:V L) :=
  match row with
  | [] => []
  | (v,(_,ls))::tail => if eqV L x v then ls else lookup tail x
  end.
Definition readAt R g o : list entry :=
  map (fun x => (x, (dist g o x, if dist g o x <=? R then near g x else []))) (names L).

Lemma lookup_map (r:V L->nat*list (V L)) x xs : In x xs ->
  lookup (map (fun y=>(y,r y)) xs) x = snd (r x).
Proof.
 induction xs as [|y xs ih]; [contradiction|].
 intros [eq | h].
 - subst. cbn. destruct (r x); cbn. destruct (eqV L x x); congruence.
 - cbn. destruct (eqV L x y) as [eq|ne].
   + subst. destruct (r y); cbn. destruct (eqV L y y); congruence.
   + destruct (r y); cbn. destruct (eqV L x y); [contradiction|exact (ih h)].
Qed.

Lemma visible R g o x : dist g o x <= R -> lookup (readAt R g o) x = near g x.
Proof.
 intro h. unfold readAt. rewrite lookup_map; [|apply every].
 cbn. rewrite (proj2 (Nat.leb_le _ _) h). reflexivity.
Qed.

Definition touches (l:lists) d w := existsb (fun u=>length (l u)=?d) (l w).
Definition test (l:lists) o d := length (filter (touches l d) (l o)) =? 1.
Definition want g o := test (near g) o (mu g).
Definition leaf g := mu g =? 1.
Definition problem R := {| world:=Graph; observer:=V L; data:=list entry;
                              see:=readAt R; ask:=want |}.
Definition degree (o:V L) (r:list entry) (b:bool) :=
  test (lookup r) o (if b then 1 else 2)=true.

Lemma one_step g x y : In y (near g x) -> dist g x y<=1.
Proof. intro h. apply shortest. eapply more; [apply step;exact h|apply zero]. Qed.

Lemma local_hits R (deep:2<=R) g o d :
    test (lookup (readAt R g o)) o d=test (near g) o d.
Proof.
 unfold test. rewrite visible by (eapply Nat.le_trans; [apply shortest; apply zero|lia]).
 f_equal. f_equal. apply filter_ext_in.
 intros w hw. unfold touches. rewrite visible by (pose proof (one_step _ _ _ hw);lia).
 apply eq_true_iff_eq. rewrite !existsb_exists.
 assert (all:forall u, In u (near g w) -> lookup (readAt R g o) u=near g u).
 { intros u hu. apply visible. apply Nat.le_trans with 2; [|exact deep].
   apply shortest. apply more with w; [apply step;auto|].
   apply more with u; [apply step;auto|apply zero]. }
 split; intros [u [h p]]; exists u; rewrite (all u h) in *; auto.
Qed.

Lemma cubic (g:Graph) (h:mu g=3) o :
    test (near g) o 3=false /\ test (near g) o 2=false.
Proof.
 assert (all:forall v,length (near g v)=3).
 { intro v. unfold near. pose proof (low g v). pose proof (cap g v). lia. }
 assert (hit:forall w,In w (near g o) -> touches (near g) 3 w=true).
 { intros w hw. apply existsb_exists. exists o. split.
   - apply step. rewrite sym. apply step; assumption.
   - rewrite all. reflexivity. }
 assert (miss:forall w,touches (near g) 2 w=false).
 { intro w. apply not_true_is_false. intro eq. apply existsb_exists in eq.
   destruct eq as [u [_ wrong]]. rewrite all in wrong. discriminate. }
 assert (yes:filter (touches (near g) 3) (near g o)=near g o).
 { revert hit. generalize (near g o). intros xs. induction xs as [|w xs ih]; intro t; [auto|].
   cbn. rewrite (t w (or_introl eq_refl)), ih; [auto|].
   intros v a. apply t. right; exact a. }
 assert (no:filter (touches (near g) 2) (near g o)=[]).
 { clear hit yes. induction (near g o) as [|w xs ih]; [auto|]. cbn. rewrite miss,ih. auto. }
 unfold test. rewrite yes,no,all. auto.
Qed.

Lemma degree_test g o : test (near g) o (if leaf g then 1 else 2)=want g o.
Proof.
 destruct (attained g) as [v p]. pose proof (nonempty g v) as lo.
 pose proof (cap g v) as hi. change (deg g v=mu g) in p.
 change (deg g v<=3) in hi. unfold leaf,want.
 assert (a:mu g=1 \/ mu g=2 \/ mu g=3) by lia.
 destruct a as [e|[e|e]]; rewrite e; try reflexivity.
 destruct (cubic g e o) as [u w]. cbn. rewrite u,w. auto.
Qed.

Lemma leaf_correct R (deep:2<=R) : serves (problem R) degree leaf.
Proof.
 intros g o. change (test (lookup (readAt R g o)) o (if leaf g then 1 else 2)=true <-> want g o=true).
 rewrite (local_hits R deep), degree_test. tauto.
Qed.

Lemma leaf_sufficient R (deep:2<=R) : sufficient (problem R) leaf.
Proof. exists degree. exact (leaf_correct R deep). Qed.

Definition flexible g := forall o,test (near g) o 1=test (near g) o 2.

Lemma fixed_iff R (deep:2<=R) (f:code (problem R)) :
  serves (problem R) degree f <-> forall g,f g=leaf g \/ flexible g.
Proof.
 split.
 - intros h g. destruct (Bool.bool_dec (f g) (leaf g)) as [eq|ne]; [left;auto|].
   right. intro o.
   specialize (h g o). pose proof (leaf_correct R deep g o) as ref.
   change (degree o (readAt R g o) (f g)<->want g o=true) in h.
   change (degree o (readAt R g o) (leaf g)<->want g o=true) in ref.
   unfold degree in h,ref. rewrite (local_hits R deep) in h,ref.
   apply eq_true_iff_eq. destruct (f g),(leaf g); try contradiction; simpl in h,ref; tauto.
 - intros u g o. change (degree o (readAt R g o) (f g) <-> want g o=true).
   unfold degree. rewrite (local_hits R deep), <- degree_test.
   destruct (u g) as [eq|same]; [rewrite eq;tauto|].
   destruct (f g), (leaf g); rewrite ?(same o); tauto.
Qed.

Lemma flexible_isolated R (deep:2<=R) g (h:flexible g) : ~active (problem R) g.
Proof.
 intros [q [o [s ne]]]. change (readAt R g o=readAt R q o) in s.
 change (want g o<>want q o) in ne. apply ne.
 rewrite <- (degree_test q o), <- (degree_test g o).
 assert (r:test (near g) o (if leaf g then 1 else 2)=test (near g) o (if leaf q then 1 else 2)).
 { destruct (leaf g), (leaf q); rewrite ?(h o); auto. }
 rewrite r. rewrite <- (local_hits R deep g), <- (local_hits R deep q). rewrite s. auto.
Qed.
End Geometry.
