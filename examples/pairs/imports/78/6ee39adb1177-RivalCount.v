From Stdlib Require Import Arith ZArith List Lia Sorting.Permutation.
Require Import PolynomialRows SplitRows MeterForm LastNode CellLaw DeepCells CounterAmounts ModelsAndTests.
Import ListNotations.
Local Open Scope Z_scope.

Definition alt k ys A d w z := count k z+delta ys A d w z.

Lemma rival k ys A d w (card:length (0::ys)=k)
    (factor:unit_at k w) (cover:forall j,In j ys -> j<=A)
    (safe:forall x,0<=x -> deep w (bits d*product (x+A) ys)) : model k (alt k ys A d w).
Proof.
  split.
  - intros x y lo le. unfold alt.
    pose proof (ordered k x y lo le). pose proof (upward _ _ d w _ _ cover lo le);lia.
  - destruct factor as [z eq].
    set (u:=(2*z+1)*bits d).
    set (f:=fun x=>1*poly k x+u*product (x+A) ys).
    assert (h:form k 1 f).
    { pose proof (pad_zero _ _ _ (prod_translate ys A)) as small.
      change (S (length ys)=k) in card. rewrite card in small.
      pose proof (combine _ _ _ _ _ 1 u (of_grade _ _ _ _ _ (monic k)) small) as top.
      rewrite Z.mul_0_r,Z.add_0_r,Z.mul_1_l in top;exact top. }
    exists (fun _=>f). split;[exact (constant_family _ _ h)|].
    intros b x pos. unfold f,alt,u;rewrite truthful by assumption.
    pose proof (exact_delta _ _ _ _ x (safe x pos)) as e.
    replace (1*(fact k*count k x)+(2*z+1)*bits d*product (x+A) ys-
       fact k*(count k x+delta ys A d w x)) with
      ((2*z+1)*(bits d*product (x+A) ys-bits w*delta ys A d w x)) by (rewrite eq;ring).
    rewrite e,Z.sub_diag,Z.mul_0_r;apply Z.divide_0_r.
Qed.

Lemma cover_course i ys k w (h:ready k w (i::ys)) d (rad:radius i (i::ys)=S d)
    (enough:(w<=d+cost i ys)%nat) A (a:0<=A) :
    forall x,0<=x -> deep w (bits d*product (x+A) ys).
Proof.
  intros x pos. apply (integral _ _ _ w d (whole _ _ _ h) (proj1 (proj2 (proj2 (proj2 h))))
   (base k w (proj1 h)) enough rad);lia.
Qed.

Lemma same_drop i ys k w (h:ready k w (i::ys)) d (rad:radius i (i::ys)=S d)
    (enough:(w<=d+cost i ys)%nat) p (big:(S d<=p)%nat) n (pos:0<=n)
    (on:near i n (S d)) :
  deep (d+cost i ys-w) (delta ys (bits p) d w n) /\
  ~deep (S (d+cost i ys-w)) (delta ys (bits p) d w n).
Proof.
  assert (ap:0<=bits p) by (pose proof (positive p);lia).
  pose proof (exact_delta _ _ _ _ n (cover_course _ _ _ _ h _ rad enough _ ap n pos)) as eq.
  assert (shift:near i (n+bits p) (radius i (i::ys))).
  { rewrite rad;apply (transit _ n);[exact on|apply (down _ _ p);[assumption|apply plus_in]]. }
  destruct (side _ _ _ (proj1 (whole _ _ _ h)) shift) as [miss rent].
  destruct (prod_exact _ _ miss) as [z b]. rewrite rent in b;rewrite b in eq.
  set (e:=(d+cost i ys-w)%nat).
  assert (id:(d+cost i ys=w+e)%nat) by (unfold e;lia).
  assert (paid:report e (delta ys (bits p) d w n) 1).
  { exists z. apply (proj1 (Z.mul_cancel_l _ _ (bits w) (nonzero w))).
    rewrite eq,!Z.mul_assoc,<-!concat,id;f_equal;ring. }
  split;[exact (pay _ _ _ paid)|exact (odd _ _ paid)].
Qed.

Lemma other_drop j ys d w p q (h:In j ys) (le:(w+q<=p)%nat)
    (safe:deep w (bits d*product (j+bits p) ys)) :
    deep q (delta ys (bits p) d w j).
Proof.
  apply (down_scale _ w). rewrite exact_delta by exact safe.
  unfold deep;apply Z.divide_mul_r.
  destruct (pull _ _ h) as [ys' perm].
  rewrite (prod_turn _ _ _ perm). cbn [product].
  replace (j+bits p-j) with (bits p) by ring.
  apply Z.divide_mul_l;now apply raise_bits.
Qed.
Lemma large p : Z.of_nat p<=bits p.
Proof. induction p;[change (0<=1);lia|rewrite twice,Nat2Z.inj_succ;pose proof (positive p);lia]. Qed.

Lemma perm_ready k w xs ys (h:ready k w xs) (p:Permutation xs ys) : ready k w ys.
Proof.
  destruct h as [u [nd [len [pos seen]]]]. split;[assumption|split;[exact (Permutation_NoDup p nd)|]].
  split;[rewrite <-(Permutation_length p);exact len|].
  split;intros j q;apply (Permutation_in j (Permutation_sym p)) in q.
  - exact (pos j q).
  - unfold ask;rewrite <-(same_price _ _ j p);apply seen;assumption.
Qed.

Theorem withhold k w xs t i (h:ready k w xs) (hi:In i xs)
    (miss:(t i<ask w xs i)%nat) :
   exists f,model k f /\ reads k xs t f /\
      forall n,0<=n -> near i n (radius i xs) -> ~deep (ask w xs i) (f n).
Proof.
  destruct (pull _ _ hi) as [ys perm].
  pose proof (perm_ready _ _ _ _ h perm) as new.
  pose proof (whole _ _ _ new) as ok.
  pose proof (proj1 (proj2 (proj2 (proj2 new)))) as points.
  assert (pay:(w+ask w xs i=cost i ys+radius i (i::ys))%nat).
  { rewrite (exact_price _ _ _ h _ hi),(same_price _ _ _ perm).
    unfold price;rewrite charges;reflexivity. }
  assert (width:(0<radius i (i::ys))%nat).
  { destruct ys as [|j ys].
    - cbn [cost] in pay;lia.
    - pose proof (proj1 ok) as nd;inversion nd;subst.
      assert (ne:i<>j) by (intro e;subst;cbn [In] in *;intuition congruence).
      pose proof (reach i j (i::j::ys) (or_intror (or_introl eq_refl)) ne);lia. }
  destruct (radius i (i::ys)) as [|d] eqn:rad;[lia|].
  assert (enough:(w<=d+cost i ys)%nat) by lia.
  set (p:=(S d+sumOn (fun j=>Z.to_nat j+w+t j) ys)%nat).
  assert (big:(S d<=p)%nat) by (unfold p;lia).
  assert (bound:forall j, In j ys -> (Z.to_nat j+w+t j<=p)%nat).
  { intros j mem;unfold p. pose proof (below_sum (fun j=>(Z.to_nat j+w+t j)%nat) ys j mem);cbv beta in H;lia. }
  assert (cover:forall j, In j ys -> j<=bits p).
  { intros j m;specialize (bound j m);pose proof (large p);lia. }
  pose proof (cover_course _ _ _ _ new _ rad enough (bits p)
    ltac:(pose proof (positive p);lia)) as safe.
  assert (on:forall n,0<=n -> near i n (S d) ->
      deep (d+cost i ys-w) (delta ys (bits p) d w n) /\
      ~deep (ask w xs i) (delta ys (bits p) d w n)).
  { intros n pos near0. replace (ask w xs i) with (S (d+cost i ys-w)) by lia.
    exact (same_drop _ _ _ _ new _ rad enough _ big _ pos near0). }
  exists (alt k ys (bits p) d w).
  split;[exact (rival _ _ _ _ _ (proj1 (proj2 (proj2 new))) (proj1 new) cover safe)|].
  split.
  - intros j mem. unfold alt;rewrite Z.add_simpl_l.
    destruct (Permutation_in _ perm mem) as [eq|rest].
    + subst j. eapply falls;[|exact (proj1 (on i (points _ (or_introl eq_refl)) (here _ _)))];lia.
    + exact (other_drop j ys d w p (t j) rest ltac:(specialize (bound j rest);lia)
        (safe j (points _ (or_intror rest)))).
  - intros n pos near0 yes. apply (proj2 (on n pos ltac:(now rewrite (perm_rad _ _ _ perm),rad in near0))).
    unfold alt in yes. pose proof (cell _ _ _ h i hi n pos near0) as start.
    unfold deep in *;eapply Z.divide_add_cancel_r;[exact start|exact yes].
Qed.

Theorem precise k w xs t B (h:ready k w xs)
   (late:forall i,In i xs -> (ask w xs i<=B)%nat) :
   supported k xs t B <-> forall i,In i xs -> (ask w xs i<=t i)%nat.
Proof.
  split;[|exact (enough _ _ _ _ _ h late)].
  intros ok i mem;destruct (le_lt_dec (ask w xs i) (t i)) as [le|gap];[assumption|exfalso].
  destruct (withhold k w xs t i h mem gap) as [f [model0 [same no]]].
  destruct (ok f model0 same i mem) as [n [pos [on hit]]].
  exact (no n pos on (falls _ _ _ (late i mem) hit)).
Qed.
