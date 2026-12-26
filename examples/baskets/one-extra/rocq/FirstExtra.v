From Stdlib Require Import Arith Lia Bool.
Require Import RunNames Isolated.

Definition someN (p : nat -> Prop) := exists i,p i.
Definition quotient (a b : nat) := a/b.
Definition residue (a b : nat) := a mod b.
Fixpoint reach (n : nat) (f : nat -> bool) : bool :=
  match n with 0 => false | S k => reach k f || f k end.
Fixpoint tally (n : nat) (f : nat -> bool) : nat :=
  match n with 0 => 0 | S k => tally k f + (if f k then 1 else 0) end.

Definition InRange : nat -> nat -> Prop :=
fun p r => both (leN three p) (leN two r)
.

Definition Optimal : nat -> nat -> Policy -> Prop :=
fun p r f => both (Scope p r (Cost p r) f) (Sound p r f)
.

Definition Size : nat -> nat -> nat :=
fun p r => mulN (half r) p
.

Definition Slack : nat -> nat -> nat :=
fun p r => subN (Size p r) p
.

Definition Middle : nat -> nat -> nat :=
fun p r => mulN (spare r) (half (mulN p (subN p one)))
.

Definition Partner : nat -> nat -> Policy -> nat -> nat -> nat -> Prop :=
fun p r f d i e => both (ltN e p)
  (eqN (f d (subN r (successor i))) (f e i))
.

Definition Hit : nat -> nat -> Policy -> nat -> bool :=
fun p r f j => reach p (fun e =>
  sameN (f (residue j p) (subN r (successor (quotient j p)))) (f e (quotient j p)))
.

Definition Score : nat -> nat -> Policy -> nat :=
fun p r f => addN (Middle p r) (tally (Size p r) (Hit p r f))
.

Definition Late : nat -> nat -> nat -> nat -> nat :=
fun p q d i => choose (early (Pack p i d) q)
  (Pack p (successor i) (Next p (Next p d))) (Pack p i (Next p d))
.

Definition Layout : nat -> nat -> nat -> Policy :=
fun p r q d j => choose (early j (addN (half r) (spare r)))
  (Assign p r d j) (Late p q d (subN r (successor j)))
.

Definition ExistsScore : nat -> nat -> nat -> Prop :=
fun p r s => somePolicy (fun f => both (Optimal p r f) (eqN (Score p r f) s))
.

Definition MiddleLaw : Prop :=
allN (fun p => allN (fun r => allPolicy (fun f => implies (InRange p r)
  (implies (Optimal p r f) (implies (eqN (spare r) one)
    (allN (fun d => implies (ltN d p) (eqN (f d (half r)) (f zero (half r))))))))))
.

Definition PartnerLaw : Prop :=
allN (fun p => allN (fun r => allPolicy (fun f => implies (InRange p r)
  (implies (Optimal p r f) (allN (fun d => allN (fun i =>
    implies (ltN d p) (implies (ltN i (half r))
    (allN (fun e => implies (Partner p r f d i e)
      (both (neN d e) (allN (fun u => implies (Partner p r f d i u) (eqN e u))))))))))))))
.

Definition ForcedLaw : Prop :=
allN (fun p => allN (fun r => allPolicy (fun f => implies (InRange p r)
  (implies (Optimal p r f) (allN (fun d => implies (ltN d p)
   (someN (fun e => Partner p r f d (subN (half r) one) e))))))))
.

Definition BoundsLaw : Prop :=
allN (fun p => allN (fun r => allPolicy (fun f => implies (InRange p r)
  (implies (Optimal p r f)
    (both (leN (addN (Middle p r) p) (Score p r f))
          (leN (Score p r f) (addN (Middle p r) (Size p r))))))))
.

Definition LayoutLaw : Prop :=
allN (fun p => allN (fun r => allN (fun q => implies (InRange p r)
  (implies (leN q (Slack p r)) (Optimal p r (Layout p r q))))))
.

Definition TailLaw : Prop :=
allN (fun p => allN (fun r => allN (fun q => implies (InRange p r)
  (implies (leN q (Slack p r)) (allN (fun j => implies (ltN j (Size p r))
    (iffP (eqB (Hit p r (Layout p r q) j) lit) (leN q j))))))))
.

Definition ExactLaw : Prop :=
allN (fun p => allN (fun r => allN (fun s => implies (InRange p r)
  (iffP (ExistsScore p r s)
    (both (leN (addN (Middle p r) p) s) (leN s (addN (Middle p r) (Size p r))))))))
.

Definition DeskLaw : Prop :=
allN (fun s => iffP (ExistsScore four nine s) (both (leN ten s) (leN s (addN ten (addN ten two)))))
.

Definition HeadroomLaw : Prop :=
both (eqN (Cost four ten) (addN ten ten))
  (allN (fun r => iffP (Possible four r (power five)) (leN r (mulN four four))))
.

Lemma ar p r (a : InRange p r) :
  3<=p /\ 1<=half r /\ spare r<=1 /\ r=half r+half r+spare r.
Proof.
  unfold InRange,both,leN,three,two in a. pose proof (half_info r). lia.
Qed.

Lemma cost p r (a : InRange p r) : Cost p r=half r*p+spare r.
Proof.
  destruct (ar _ _ a) as [hp [_ [_ z]]].
  unfold Cost,zero,choose,sameN,addN,maxN,mulN.
  rewrite (proj2 (Nat.eqb_neq p 0) ltac:(lia)). nia.
Qed.

Lemma reached p (g : nat -> bool) :
    reach p g=true <-> exists i,i<p /\ g i=true.
Proof.
  induction p as [|p ih].
  - split; [discriminate|intros [i [h _]];lia].
  - cbn [reach]. rewrite orb_true_iff,ih. split.
    + intros [[i [hi e]]|e].
      * exists i. split;[lia|assumption].
      * exists p. split;[lia|assumption].
    + intros [i [hi e]]. destruct (Nat.eq_dec i p) as [eq|ne].
      * subst. now right.
      * left. exists i. split;[lia|assumption].
Qed.

Lemma saturated p r f (a : InRange p r) (o : Optimal p r f)
    d i (hd : d<p) (hi : i<r) :
    exists x, x<half r*p+spare r /\ f d i=f (x mod p) (x/p).
Proof.
  pose proof (ar _ _ a) as [hp [_ [b z]]].
  set (n:=half r*p+spare r).
  set (hit:=fun j => Nat.eqb (f d i) (f (j mod p) (j/p))).
  destruct (reach n hit) eqn:k.
  - apply reached in k. destruct k as [j [l w]]. exists j. split;[exact l|].
    exact (proj1 (Nat.eqb_eq _ _) w).
  - assert (no : forall j, j<n -> f d i<>f (j mod p) (j/p)).
    { intros j l e. assert (u : reach n hit=true).
      { apply reached. exists j. split;[exact l|]. apply Nat.eqb_eq. exact e. }
      congruence. }
    set (code:=fun j=> if Nat.ltb j n then f (j mod p) (j/p) else f d i).
    exfalso. apply (Nat.nle_succ_diag_l n).
    apply (proj1 (capacity_law (S n) n)). exists code. split.
    + intros j _. change (ltN (code j) (half r*p+spare r)). rewrite <- (cost _ _ a). unfold code.
      destruct (Nat.ltb j n) eqn:g.
      * apply Nat.ltb_lt in g. exact (proj1 o _ _ (Nat.mod_upper_bound _ p ltac:(lia))
          (proj1 (slot_rank p r j ltac:(lia) g))).
      * exact (proj1 o d i hd hi).
    + apply (proj2 (label_law _ _)). intros x y hx hy eq.
      unfold code,eqN in eq. unfold ltN in hx,hy.
      destruct (Nat.ltb x n) eqn:u, (Nat.ltb y n) eqn:v;
        (apply Nat.ltb_lt in u || apply Nat.ltb_ge in u);
        (apply Nat.ltb_lt in v || apply Nat.ltb_ge in v).
      * destruct (slot_rank p r x ltac:(lia) u) as [l c].
        destruct (slot_rank p r y ltac:(lia) v) as [m g].
        assert (co : Together r (x mod p) (x/p) (y mod p) (y/p)).
        { split; [exact l|]. split;[exact m|]. unfold either,eqN,leN,successor,addN.
          destruct c as [c|[h1 [cx kx]]],g as [g|[h2 [gy ky]]];try lia.
          left. rewrite cx,gy. reflexivity. }
        destruct (proj2 o _ _ _ _ (Nat.mod_upper_bound x p ltac:(lia))
          (Nat.mod_upper_bound y p ltac:(lia)) co eq) as [d1 k1].
        unfold eqN in d1,k1 |- *.
        pose proof (Nat.div_mod x p ltac:(lia)) as t. rewrite d1,k1 in t.
        rewrite t at 1. symmetry. apply Nat.div_mod. lia.
      * elim (no x u (eq_sym eq)).
      * elim (no y v eq).
      * unfold eqN. lia.
Qed.

Theorem middle_law : MiddleLaw.
Proof.
  intros p r f a o odd d hd.
  change (spare r=1) in odd. pose proof (ar _ _ a) as [hp [_ [_ z]]].
  assert (hr : half r<r) by lia.
  destruct (saturated _ _ _ a o d _ hd hr) as [x [b e]].
  destruct (slot_rank p r x ltac:(lia) b) as [l c].
  destruct c as [c|[_ [w k]]].
  - assert (co : Together r d (half r) (x mod p) (x/p)).
    { split; [exact hr|]. split; [exact l|]. right. unfold leN,addN,successor. lia. }
    pose proof (proj2 (proj2 o _ _ _ _ hd (Nat.mod_upper_bound x p ltac:(lia)) co e)) as u.
    unfold eqN in u. lia.
  - rewrite k,w,Nat.Div0.mod_mul in e by lia. exact e.
Qed.

Theorem partner_law : PartnerLaw.
Proof.
  intros p r f a o d i hd hi e [he q].
  pose proof (ar _ _ a). unfold ltN in hi. unfold eqN,subN,successor in q. split.
  - intro w.
    assert (co : Together r d (r-S i) e i).
    { split;[unfold ltN;lia|]. split;[unfold ltN;lia|]. left. assumption. }
    pose proof (proj2 (proj2 o _ _ _ _ hd he co q)) as t. unfold eqN in t. lia.
  - intros u [hu g].
    assert (co : Together r e i u i).
    { unfold Together,ltN,both,either,leN,addN,successor. lia. }
    exact (proj1 (proj2 o _ _ _ _ he hu co (eq_trans (eq_sym q) g))).
Qed.

Theorem forced_law : ForcedLaw.
Proof.
  intros p r f a o d hd.
  pose proof (ar _ _ a) as [hp [hh [b z]]]. set (j:=half r+spare r).
  assert (late : j<r) by (unfold j;lia).
  destruct (saturated p r f a o d j hd late) as [x [l e]].
  destruct (slot_rank p r x ltac:(lia) l) as [t c].
  pose proof (Nat.mod_upper_bound x p ltac:(lia)) as u.
  destruct c as [c|[odd [w k]]].
  - assert (first : x/p=half r-1).
    { destruct (Nat.eq_dec (x/p) (half r-1)) as [yes|no]; [exact yes|].
      assert (co : Together r d j (x mod p) (x/p)).
      { split;[exact late|]. split;[exact t|]. right. unfold leN,addN,successor,j. lia. }
      pose proof (proj2 (proj2 o _ _ _ _ hd u co e)) as bad. unfold eqN,j in bad. lia. }
    exists (x mod p). split; [assumption|]. unfold subN,one,successor,eqN. rewrite first in e.
    replace (r-S (half r-1)) with j by (unfold j;lia). exact e.
  - rewrite k,w,Nat.Div0.mod_mul in e by lia.
    pose proof (middle_law p r f a o odd d hd) as g.
    assert (co : Together r d j d (half r)).
    { split;[exact late|]. split;[unfold ltN;lia|]. left. reflexivity. }
    pose proof (proj2 (proj2 o _ _ _ _ hd hd co (eq_trans e (eq_sym g)))) as bad.
    unfold eqN,j in bad. lia.
Qed.

Lemma hit_iff p r j f :
    Hit p r f j=true <-> exists e, e<p /\ f (j mod p) (r-S(j/p))=f e (j/p).
Proof.
  unfold Hit. rewrite reached. unfold subN,successor,residue,quotient,sameN.
  split;intros [i [l h]]; exists i;split;[exact l|now apply Nat.eqb_eq|exact l|now apply Nat.eqb_eq].
Qed.

Lemma tally_top n g : tally n g<=n.
Proof.
  induction n as [|k ih]; [reflexivity|].
  cbn [tally]. destruct (g k);lia.
Qed.

Lemma tally_low n q g (all : forall i,i<n -> q<=i -> g i=true) : n-q<=tally n g.
Proof.
  induction n as [|i ih]; [cbn;lia|].
  cbn [tally]. specialize (ih ltac:(intros;apply all;lia)).
  destruct (Nat.le_gt_cases q i) as [le|gt]; [rewrite all by lia|];lia.
Qed.

Lemma tally_eq n q g (all : forall i,i<n -> (g i=true <-> q<=i)) : tally n g=n-q.
Proof.
  induction n as [|i ih]; [reflexivity|].
  cbn [tally]. rewrite ih by (intros;apply all;lia).
  specialize (all i ltac:(lia)). destruct (g i);intuition lia.
Qed.

Theorem bounds_law : BoundsLaw.
Proof.
  intros p r f a o. pose proof (ar _ _ a) as [hp [hh [_ _]]].
  assert (step : (half r-1)*p+p=Size p r) by (unfold Size,mulN;nia).
  assert (h : forall j,j<Size p r -> (half r-1)*p<=j -> Hit p r f j=true).
  { intros j b w.
    assert (hi : j/p<half r) by (apply Nat.Div0.div_lt_upper_bound;unfold Size,mulN in *;nia).
    assert (lo : half r-1<=j/p) by (apply Nat.div_le_lower_bound;nia).
    apply hit_iff. replace (j/p) with (half r-1) by lia.
    exact (forced_law _ _ _ a o _ (Nat.mod_upper_bound j p ltac:(lia))). }
  pose proof (tally_low _ _ _ h). pose proof (tally_top (Size p r) (Hit p r f)).
  unfold leN,Score,both,addN. lia.
Qed.

Lemma rotate p d (hp : 3<=p) (hd : d<p) :
    Next p d<p /\ Next p (Next p d)<p /\ Next p d<>d /\ Next p (Next p d)<>d /\
    Next p (Next p d)<>Next p d.
Proof.
  assert (step : forall x, Next p x = if Nat.eqb (S x) p then 0 else S x) by (intro;reflexivity).
  destruct (proj1 (rotate_law p d d ltac:(unfold leN,two;lia) hd hd)) as [u v].
  destruct (proj1 (rotate_law p _ _ ltac:(unfold leN,two;lia) u u)) as [w z].
  repeat split;try assumption. rewrite step,step.
  destruct (Nat.eqb (S d) p) eqn:e.
  - apply Nat.eqb_eq in e. rewrite (proj2 (Nat.eqb_neq 1 p) ltac:(lia)). lia.
  - apply Nat.eqb_neq in e. destruct (Nat.eqb (S (S d)) p) eqn:g.
    + apply Nat.eqb_eq in g. lia.
    + lia.
Qed.

Lemma initial p r q d i (a : InRange p r) (lo : i<half r+spare r) :
    Layout p r q d i=Assign p r d i /\
    ((i<half r /\ Layout p r q d i=Pack p i d) \/
      (i=half r /\ spare r=1 /\ Layout p r q d i=half r*p)).
Proof.
  pose proof (ar _ _ a) as [hp [hh [b z]]].
  unfold Layout,choose,early,addN. rewrite (proj2 (Nat.ltb_lt _ _) lo).
  split;[reflexivity|].
  destruct (shape p r d i ltac:(lia) ltac:(lia)) as [x|[x|[y e]]].
  - now left.
  - now right.
  - lia.
Qed.

Lemma initial_eq p r q d i (a : InRange p r) (lo : i<half r) :
    Layout p r q d i=Pack p i d.
Proof.
  destruct (proj2 (initial p r q d i a ltac:(lia))) as [[_ h]|[h _]];[exact h|lia].
Qed.

Lemma later p r q d i (lo : half r+spare r<=i) :
    Layout p r q d i=Late p q d (r-S i).
Proof.
  unfold Layout,choose,early,addN. rewrite (proj2 (Nat.ltb_ge _ _) lo). reflexivity.
Qed.

Lemma packed_late p r q d i (a : InRange p r) (budget : q<=Slack p r)
    (hd : d<p) (hi : i<r) (lo : half r+spare r<=i) :
    exists t e,t<half r /\ r-S i<=t /\ e<p /\ e<>d /\ Layout p r q d i=Pack p t e.
Proof.
  pose proof (ar _ _ a) as [hp [hh [_ z]]].
  destruct (rotate p d hp hd) as [u [v [w [x _]]]].
  rewrite (later _ _ _ _ _ lo). unfold Late,choose,early,successor.
  destruct (Nat.ltb (Pack p (r-S i) d) q) eqn:h.
  - apply Nat.ltb_lt in h.
    assert (t : S (r-S i)<half r).
    { unfold Slack,Size,mulN,subN in budget. unfold Pack,mulN,addN in h. nia. }
    exists (S (r-S i)),(Next p (Next p d)). repeat split;auto;lia.
  - exists (r-S i),(Next p d). repeat split;auto;lia.
Qed.

Lemma late_inj p q d i j (hp : 3<=p) (hd : d<p) (e : Late p q d i=Late p q d j) : i=j.
Proof.
  destruct (rotate _ _ hp hd) as [u [v [_ [_ ne]]]].
  unfold Late,choose,early,successor in e.
  destruct (Nat.ltb (Pack p i d) q), (Nat.ltb (Pack p j d) q).
  - pose proof (proj1 (clash _ _ _ _ _ v v e)). lia.
  - elim (ne (proj2 (clash _ _ _ _ _ v u e))).
  - elim (ne (eq_sym (proj2 (clash _ _ _ _ _ u v e)))).
  - exact (proj1 (clash _ _ _ _ _ u u e)).
Qed.

Lemma no_mixed p r q d i e j (a : InRange p r) (budget : q<=Slack p r)
    (hd : d<p) (he : e<p) (hi : i<r)
    (u : half r+spare r<=i) (v : j<half r+spare r)
    (legal : d=e \/ S i+S j<=r)
    (eq : Layout p r q d i=Layout p r q e j) : False.
Proof.
  destruct (packed_late p r q d i a budget hd hi u) as [t [z [tb [lb [zb [ne code]]]]]].
  rewrite code in eq.
  destruct (proj2 (initial p r q e j a v)) as [[_ w]|[_ [_ w]]];rewrite w in eq.
  - pose proof (clash _ _ _ _ _ zb he eq). lia.
  - pose proof (room _ _ _ _ tb zb). lia.
Qed.

Theorem layout_law : LayoutLaw.
Proof.
  intros p r q a budget. pose proof (ar _ _ a) as [hp [_ [_ z]]]. unfold leN in budget. split.
  - intros d i hd hi. unfold ltN in hd,hi.
    destruct (Nat.lt_ge_cases i (half r+spare r)) as [l|l].
    + rewrite (proj1 (initial p r q d i a l)). exact (range_law p r d i hd hi).
    + destruct (packed_late p r q d i a budget hd hi l) as [k [e [kb [_ [eb [_ eq]]]]]].
      rewrite eq,(cost _ _ a). pose proof (room _ _ _ _ kb eb). unfold ltN. lia.
  - intros d i e j hd he [hi [hj c]] eq.
    unfold either,eqN,leN,successor,addN in c. unfold eqN in eq.
    unfold ltN in hd,he,hi,hj.
    destruct (Nat.lt_ge_cases i (half r+spare r)) as [x|x],
      (Nat.lt_ge_cases j (half r+spare r)) as [y|y].
    + rewrite (proj1 (initial _ _ _ _ _ a x)),(proj1 (initial _ _ _ _ _ a y)) in eq.
      exact (sound_law _ _ _ _ _ _ hd he (conj hi (conj hj c)) eq).
    + elim (no_mixed _ _ _ _ _ _ _ a budget he hd hj y x ltac:(lia) (eq_sym eq)).
    + elim (no_mixed _ _ _ _ _ _ _ a budget hd he hi x y c eq).
    + assert (d=e) by lia. subst e.
      rewrite (later _ _ _ _ _ x),(later _ _ _ _ _ y) in eq.
      pose proof (late_inj _ _ _ _ _ hp hd eq).
      unfold both,eqN. lia.
Qed.

Theorem tail_law : TailLaw.
Proof.
  intros p r q a _ j jbound. pose proof (ar _ _ a) as [hp [hh [_ z]]].
  unfold ltN,Size,mulN in jbound.
  assert (s : j/p<half r) by (apply Nat.Div0.div_lt_upper_bound;nia).
  pose proof (Nat.mod_upper_bound j p ltac:(lia)) as u.
  destruct (rotate _ _ hp u) as [rot [rot2 _]].
  assert (k : Pack p (j/p) (j mod p)=j).
  { unfold Pack,mulN,addN. pose proof (Nat.div_mod j p ltac:(lia)). nia. }
  assert (lo : half r+spare r<=r-S (j/p)) by lia.
  assert (w : r-S (r-S (j/p))=j/p) by lia.
  unfold iffP,eqB,lit,leN. rewrite hit_iff. split.
  - intros [e [b h]].
    rewrite (later _ _ _ _ _ lo),w,(initial_eq _ _ _ _ _ a s) in h.
    unfold Late,choose,early,successor in h. rewrite k in h.
    destruct (Nat.ltb j q) eqn:v.
    + pose proof (proj1 (clash _ _ _ _ _ rot2 b h)). lia.
    + now apply Nat.ltb_ge.
  - intro h. exists (Next p (j mod p)). split; [assumption|].
    rewrite (later _ _ _ _ _ lo),w,(initial_eq _ _ _ _ _ a s).
    unfold Late,choose,early. rewrite k,(proj2 (Nat.ltb_ge _ _) h). reflexivity.
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros p r s a. split.
  - intros [f [optimal e]]. unfold eqN in e. subst s. exact (bounds_law _ _ _ a optimal).
  - intros [lo hi]. unfold leN,addN in *.
    set (q:=Middle p r+Size p r-s).
    assert (lim : q<=Slack p r) by (unfold Slack,subN,q;lia).
    exists (Layout p r q). split;[exact (layout_law _ _ _ a lim)|].
    unfold eqN,Score,addN. rewrite (tally_eq _ q _ (fun j b => tail_law p r q a lim j b)).
    unfold q. lia.
Qed.

Theorem desk_law : DeskLaw.
Proof.
  intro s. exact (exact_law four nine s ltac:(unfold InRange,both,leN,three,four,two,nine;lia)).
Qed.

Theorem headroom_law : HeadroomLaw.
Proof.
  split;[reflexivity|]. intro r.
  pose proof (Isolated.exact_law four r (power five)) as w.
  unfold iffP in w |- *. rewrite w.
  change (Nat.max r (half r*4+spare r)<=32 <-> r<=16).
  pose proof (half_info r). lia.
Qed.
