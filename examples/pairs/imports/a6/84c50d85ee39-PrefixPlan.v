(* A coordinator may use the whole list and only the lowest d
   address bits of the current witness to assign a check length. *)
From Stdlib Require Import List Arith ZArith Lia Sorting.Permutation.
Require Import PolynomialRows SplitRows MeterForm LastNode CellLaw DeepCells
   AnyRoster ModelsAndTests FullAddresses.
Require WordLifts.
Import ListNotations.
Local Open Scope nat_scope.

Definition grouped xs d (t:Z->nat) :=
  forall i j,In i xs -> In j xs -> near i j d -> t i=t j.
Definition asks xs d m B :=
  exists t,grouped xs d t /\ sumOn t xs<=m /\ supported 137 xs t B.
Definition record xs := map (fun i=>(i,rate xs i)) xs.
Fixpoint largest_at (L:list (Z*nat)) d i :=
  match L with
  | []=>O
  | (j,w)::ls=> Nat.max (if Z.eqb (i mod bits d) (j mod bits d) then w else O)
     (largest_at ls d i)
  end.
Definition plan xs d := largest_at (record xs) d.
Definition charge xs d := sumOn (plan xs d) xs.

Lemma upper xs d i u : plan xs d i<=u <->
   forall j,In j xs -> near i j d -> rate xs j<=u.
Proof.
  assert (step:forall L,largest_at L d i<=u <->
    forall j w, In (j,w) L -> near i j d -> w<=u).
  { induction L as [|[j w] ls ih].
    - cbn [largest_at];split;[intros a b c m;inversion m|lia].
    - cbn [largest_at]. rewrite Nat.max_lub_iff,ih. split.
      + intros [a b] x t [e|m] h.
        * inversion e;subst.
          pose proof (proj2 (WordLifts.mod_equal _ _ _) h) as same.
          rewrite same,Z.eqb_refl in a;exact a.
        * exact (b x t m h).
      + intro h;split.
        * destruct (Z.eqb_spec (i mod bits d) (j mod bits d)) as [same|ne];[|lia].
          apply (h j w);[left;reflexivity|apply WordLifts.mod_equal;auto].
        * intros x t m e;exact (h x t (or_intror m) e). }
  unfold plan, record;rewrite step. split.
  - intros h j mem near0;apply (h j);[|exact near0].
    apply in_map_iff;exists j;auto.
  - intros h j w m e;apply in_map_iff in m as [k [same mem]].
    inversion same;subst. auto.
Qed.

Lemma includes xs d i j (m:In j xs) (close:near i j d) : rate xs j<=plan xs d i.
Proof. exact (proj1 (upper _ _ _ _) (Nat.le_refl _) j m close). Qed.
Lemma symmetric xs d i j (h:near i j d) : plan xs d i<=plan xs d j.
Proof.
  apply upper. intros x m same. eapply includes;[exact m|exact (together _ _ _ _ h same)].
Qed.

Theorem optimum xs d m B (valid:meter xs) (late:13<=B) :
   asks xs d m B <-> charge xs d<=m.
Proof.
  split.
  - intros [f [groups [cost ok]]].
    eapply Nat.le_trans;[|exact cost]. apply monotone_sum;intros i h.
    apply upper;intros j v same. rewrite (groups i j h v same).
    exact (proj1 (exact _ _ _ valid late) ok j v).
  - intro price. exists (plan xs d);split.
    + intros i j a b e;apply Nat.le_antisymm;[apply symmetric|apply symmetric,back];assumption.
    + split;[exact price|]. apply (proj2 (exact _ _ _ valid late)).
      intros i h;exact (includes _ _ _ i h (here i _)).
Qed.

Lemma unchanged xs ys g (both:same xs ys g) d i j (a:In i xs) (b:In j xs) :
    near i j d <-> near (g i) (g j) d.
Proof.
  destruct (Z.eq_dec i j) as [->|ne];[split;intro;apply here|].
  destruct (proj2 both j i b a ltac:(congruence)) as [diff e].
  unfold near;rewrite (test_depth (j-i) d ltac:(lia)), (test_depth (g j-g i) d ltac:(lia)), e.
  reflexivity.
Qed.
Lemma stable xs ys g (both:same xs ys g) d i (h:In i xs) :
   plan xs d i=plan ys d (g i).
Proof.
  assert (costeq:forall j,In j xs -> rate xs j=rate ys (g j)).
  { intros j mem. unfold rate,ask,price;destruct (same_node _ _ _ both j mem) as [a b].
    now rewrite a,b. }
  apply Nat.le_antisymm;apply upper;intros j mem ne.
  - rewrite (costeq j mem);apply includes.
    + exact (Permutation_in _ (proj1 both) (in_map _ _ _ mem)).
    + now apply (proj1 (unchanged _ _ _ both d i j h mem)).
  - apply (Permutation_in j (Permutation_sym (proj1 both))) in mem.
    apply in_map_iff in mem as [v [<- atv]].
    rewrite <-(costeq v atv). apply includes;[exact atv|].
    exact (proj2 (unchanged _ _ _ both d i v h atv) ne).
Qed.
Theorem same_charge xs d (valid:meter xs) : charge xs d=charge addresses d.
Proof.
  destruct (shape _ valid) as [g iso]. unfold charge.
  rewrite <-(sum_perm _ _ _ (proj1 iso)). apply sum_map;apply (stable _ _ _ iso).
Qed.

Definition total d :=
  match d with
  | 0=>1781 | 1=>1574 | 2=>1438 | 3=>1149 | 4=>707 | 5=>483 | 6=>389 | _=>351 end.

Lemma short_price : forallb (fun d=>Nat.eqb (charge addresses d) (total d)) (seq 0 8)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma rates d (h:d<=7) : charge addresses d=total d.
Proof.
  pose proof short_price as test;rewrite forallb_forall in test.
  apply Nat.eqb_eq;apply test;apply in_seq;lia.
Qed.
Theorem price xs d (valid:meter xs) : charge xs d=total d.
Proof.
  rewrite (same_charge _ _ valid).
  destruct (le_lt_dec d 7) as [small|big];[exact (rates d small)|].
  assert (same:total d=351) by (destruct d as [|[|[|[|[|[|[|d]]]]]]];try lia;reflexivity).
  rewrite same;apply Nat.le_antisymm.
  - pose proof (rates 7 (Nat.le_refl 7)) as e;change (charge addresses 7=351) in e.
    rewrite <- e;apply monotone_sum;intros i mem;apply upper;intros j b h.
    apply includes;[assumption|exact (down i j d 7 ltac:(lia) h)].
  - rewrite <-(proj1 numbers);apply monotone_sum.
    intros i mem;exact (includes _ _ _ i mem (here i _)).
Qed.
Theorem all_widths xs d m B (valid:meter xs) (late:13<=B) :
    asks xs d m B <-> total d<=m.
Proof. rewrite (optimum _ _ _ _ valid late),(price _ _ valid);reflexivity. Qed.
Theorem all_lists d m B (late:13<=B) :
   (exists xs,meter xs /\ asks xs d m B) <-> total d<=m.
Proof.
  split;[intros [xs [h q]];exact (proj1 (all_widths _ _ _ _ h late) q)|].
  intro h;exists addresses;split;[exact complete|now apply (proj2 (all_widths _ _ _ _ complete late))].
Qed.
