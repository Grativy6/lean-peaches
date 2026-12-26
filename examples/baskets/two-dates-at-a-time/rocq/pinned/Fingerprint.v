From Stdlib Require Import Arith Bool Lia.
Require Import RunNames Retired CompleteTable Keep Roof.

Definition someBit (p : bool -> Prop) := exists b,p b.
Definition same (n : nat) (x y : Seen) := sameView n x y=true.
Definition rise (n : nat) (f : Rule) (x : Seen) (i : nat) :=
  Nat.ltb (Height n f x) (Height n f (flip x i)).
Definition atIndex (i : nat) : Seen := flip empty i.
Definition face (x : Seen) (i j : nat) := flip (flip x i) j.
Definition mark (b : bool) := if b then 1 else 0.
Definition pickView (b : bool) (x y : Seen) := if b then x else y.
Definition pickBit (b x y : bool) := if b then x else y.

Definition Runner : nat -> Rule -> Prop :=
fun n f => both (Allowed n f)
  (both (AtLeast n f n) (deny (AtLeast n f (successor n))))
.

Definition Ways : nat -> Rule -> Seen -> nat -> nat -> Prop :=
fun n f x i j => both (both (ltN i n) (ltN j n))
  (both (Higher n f x i) (Lower n f x j))
.

Definition Fan : nat -> Rule -> Seen -> nat -> nat -> Points :=
fun n f x i j k => pickView (sameN k i) x
  (pickView (rise n f x k) (face x k j) (face x i k))
.

Definition Slope : nat -> Rule -> nat -> bool -> Prop :=
fun n f i b => both (ltN i n) (allN (fun j => implies (ltN j n)
  (eqB (rise n f empty j) (pickBit (sameN i j) b (notB b)))))
.

Definition Alternating : nat -> bool -> Rule :=
fun n b x => half (addN (count n x) (mark (notB b)))
.

Definition Policy : nat -> nat -> bool -> Rule :=
fun n i b => edited n (Alternating n b) (atIndex i) (mark b)
.

Definition Matches : Rule -> Rule -> Prop :=
fun a b => allSeen (fun x => eqN (a x) (b x))
.

Definition Footprint : nat -> Rule -> Rule -> Prop :=
fun n f g => allSeen (fun x => iffP (Spare n f x) (Spare n g x))
.

Definition FanLaw : Prop :=
allN (fun n => allRule (fun f => allSeen (fun x => allN (fun i => allN (fun j =>
  implies (Allowed n f) (implies (Ways n f x i j)
    (both (Distinct n n (Fan n f x i j))
      (allN (fun k => implies (ltN k n) (Bend n f (Fan n f x i j k)))))))))))
.

Definition RootLaw : Prop :=
allN (fun n => allRule (fun f => implies (leN two n)
  (implies (Runner n f) (Bend n f empty))))
.

Definition SlopeLaw : Prop :=
allN (fun n => allRule (fun f => implies (leN two n) (implies (Runner n f)
  (someN (fun i => someBit (fun b => Slope n f i b))))))
.

Definition FormLaw : Prop :=
allN (fun n => allRule (fun f => allN (fun i => allB (fun b =>
  implies (leN two n) (implies (Runner n f) (implies (Slope n f i b) (Matches f (Policy n i b))))))))
.

Definition BuildLaw : Prop :=
allN (fun n => allN (fun i => allB (fun b => implies (leN two n) (implies (ltN i n)
  (both (Runner n (Policy n i b)) (Slope n (Policy n i b) i b))))))
.

Definition TemplateLaw : Prop :=
allN (fun n => allB (fun b => both (Allowed n (Alternating n b))
  (allSeen (fun x => implies (different n x empty) (CanChange n (Alternating n b) x)))))
.

Definition StarLaw : Prop :=
allN (fun n => allN (fun i => allB (fun b => implies (leN two n) (implies (ltN i n)
  (allSeen (fun x => iffP (Spare n (Policy n i b) x) (eqN (Dist n x (atIndex i)) one)))))))
.

Definition IndexLaw : Prop :=
allN (fun n => allN (fun i => allN (fun j => allB (fun b => allB (fun c =>
  implies (leN three n) (implies (ltN i n) (implies (ltN j n)
    (iffP (Footprint n (Policy n i b) (Policy n j c)) (eqN i j)))))))))
.

Definition ReadLaw : Prop :=
allN (fun n => allN (fun i => allB (fun b => allB (fun c => allN (fun j =>
  implies (ltN i n) (implies (ltN j n)
    (iffP (eqN (Policy n i b (atIndex j)) (Policy n i c (atIndex j))) (eqB b c))))))))
.

Definition TwoLaw : Prop :=
both (Matches (Policy two zero lit) (Policy two one off))
     (Matches (Policy two zero off) (Policy two one lit))
.

Definition ExactLaw : Prop :=
allN (fun n => allRule (fun f => implies (leN two n)
  (iffP (Runner n f) (someN (fun i => someBit (fun b =>
    both (ltN i n) (Matches f (Policy n i b))))))))
.

Definition RevealLaw : Prop :=
allN (fun n => allRule (fun f => allRule (fun g => allN (fun j =>
  implies (leN three n) (implies (ltN j n)
    (implies (Runner n f) (implies (Runner n g)
      (implies (Footprint n f g)
        (implies (eqN (f (atIndex j)) (g (atIndex j))) (Matches f g))))))))))
.

Lemma same_corner n x y (e : same n x y) i :
    same n (flip x i) (flip y i).
Proof.
  apply exact_point. intros k hk. unfold flip. now rewrite (proj1 (exact_point n x y) e k hk).
Qed.

Lemma transfer_bend n x y f (ok : Allowed n f) (e : same n x y) (d : Bend n f x) :
    Bend n f y.
Proof.
  destruct d as [i [j [hi [u v]]]].
  pose proof (level _ _ ok _ _ (proj1 (exact_point _ _ _) e)) as a.
  pose proof (level _ _ ok _ _ (proj1 (exact_point _ _ _) (same_corner _ _ _ e i))) as b.
  pose proof (level _ _ ok _ _ (proj1 (exact_point _ _ _) (same_corner _ _ _ e j))) as c.
  exists i,j. split;[assumption|]. unfold both,Higher,Lower. now rewrite <-a,<-b,<-c.
Qed.

Lemma fan_root n f x i j : Fan n f x i j i=x.
Proof. unfold Fan,pickView,sameN. now rewrite Nat.eqb_refl. Qed.

Lemma fan_left n k i j f x (ne : k<>i) (h : Higher n f x k) :
    Fan n f x i j k=face x k j.
Proof.
  unfold Fan,pickView,sameN,rise. rewrite (proj2 (Nat.eqb_neq _ _) ne),(proj2 (Nat.ltb_lt _ _) h).
  reflexivity.
Qed.

Lemma fan_right n k i j f x (ne : k<>i) (h : Lower n f x k) :
    Fan n f x i j k=face x i k.
Proof.
  unfold Fan,pickView,sameN,rise.
  rewrite (proj2 (Nat.eqb_neq _ _) ne),(proj2 (Nat.ltb_ge _ _) (Nat.lt_le_incl _ _ h)).
  reflexivity.
Qed.

Lemma fan_pivot n i j k x f (ok : Allowed n f)
    (w : Ways n f x i j) (hk : k<n) (ne : k<>i) :
    Fan n f x i j k k<>x k /\
      (forall l, l<>k -> l<>i -> l<>j -> Fan n f x i j k l=x l) /\
      (Fan n f x i j k i<>x i \/ Fan n f x i j k j<>x j).
Proof.
  destruct w as [_ [up down]].
  destruct (polarity _ _ ok x k hk) as [h|h].
  - assert (e : k<>j) by (intro t;subst k;unfold Higher,Lower,ltN in *;lia).
    rewrite (fan_left n k i j _ _ ne h). unfold face. split.
    + rewrite miss by assumption. rewrite tick. destruct (x k);discriminate.
    + split.
      * intros l a _ b. now rewrite !miss by assumption.
      * right. rewrite tick,miss by lia. destruct (x j);discriminate.
  - rewrite (fan_right n k i j _ _ ne h). unfold face. split.
    + rewrite tick,miss by lia. destruct (x k);discriminate.
    + split.
      * intros l a b _. now rewrite !miss by assumption.
      * left. rewrite miss by lia. rewrite tick. destruct (x i);discriminate.
Qed.

Theorem fan_law : FanLaw.
Proof.
  intros n f x i j ok w.
  pose proof (proj1 (proj1 w)) as hi. pose proof (proj2 (proj1 w)) as hj.
  pose proof (proj1 (proj2 w)) as up. pose proof (proj2 (proj2 w)) as down.
  split.
  - intros k l hk hl e. pose proof (proj1 (exact_point _ _ _) e) as each.
    destruct (Nat.eq_dec k l) as [t|u]; [exact t|].
    assert (ki : k<>i).
    { intro t. subst k. specialize (each l hl). rewrite fan_root in each.
      exact (proj1 (fan_pivot n _ _ _ _ _ ok w hl ltac:(lia)) (eq_sym each)). }
    assert (li : l<>i).
    { intro t. subst l. specialize (each k hk). rewrite fan_root in each.
      exact (proj1 (fan_pivot n _ _ _ _ _ ok w hk u) each). }
    destruct (Nat.eq_dec k j) as [kj|kj].
    + specialize (each l hl).
      rewrite (proj1 (proj2 (fan_pivot _ _ _ _ _ _ ok w hk ki)) l ltac:(lia) li ltac:(lia)) in each.
      elim (proj1 (fan_pivot _ _ _ _ _ _ ok w hl li) (eq_sym each)).
    + specialize (each k hk).
      rewrite (proj1 (proj2 (fan_pivot _ _ _ _ _ _ ok w hl li)) k u ki kj) in each.
      elim (proj1 (fan_pivot _ _ _ _ _ _ ok w hk ki) each).
  - intros k hk. destruct (Nat.eq_dec k i) as [eq|ne].
    + subst k. rewrite fan_root. exists i,j. exact w.
    + destruct (polarity _ _ ok x k hk) as [h|h].
      * rewrite (fan_left n k i j _ _ ne h). exact (proj2 (square_law n f ok x k j hk hj h down)).
      * rewrite (fan_right n k i j _ _ ne h). exact (proj2 (square_law n f ok x i k hi hk up h)).
Qed.

Lemma exhaust n i j f x y (r : Runner n f)
    (w : Ways n f x i j) (s : Spare n f y) :
    exists k,k<n /\ same n (Fan n f x i j k) y.
Proof.
  destruct (fan_law _ _ _ _ _ (proj1 r) w) as [dis b].
  destruct (find_bit (fun k => sameView n (Fan n f x i j k) y) n) as [yes|no];[exact yes|].
  set (z:=fun k=>if Nat.ltb k n then Fan n f x i j k else y).
  exfalso. apply (proj2 (proj2 r)). exists z. split.
  - intros u v hu hv e. unfold z in e. unfold ltN,successor in hu,hv.
    destruct (Nat.ltb u n) eqn:p,(Nat.ltb v n) eqn:q;
      (apply Nat.ltb_lt in p || apply Nat.ltb_ge in p);
      (apply Nat.ltb_lt in q || apply Nat.ltb_ge in q).
    + exact (dis _ _ p q e).
    + unfold eqB,lit in e. rewrite (no _ p) in e. discriminate.
    + unfold eqB,lit,sameView in e. rewrite Nat.add_comm in e.
      change (sameView n (Fan n f x i j v) y=true) in e.
      rewrite (no _ q) in e. discriminate.
    + unfold eqN. lia.
  - intros k _. unfold z. destruct (Nat.ltb k n) eqn:h; [|assumption].
    apply Nat.ltb_lt in h. exact (bent _ _ _ (b k h)).
Qed.

Lemma start n f (hn : 2<=n) (r : Runner n f) : exists x, Bend n f x.
Proof.
  destruct (proj1 (proj2 r)) as [c [d s]].
  assert (pos : 0<n) by lia.
  destruct (sameView n (c 0) empty) eqn:p.
  - destruct (sameView n (c 1) empty) eqn:q.
    + assert (h : sameView n (c 0) (c 1)=true).
      { apply exact_point. intros k hk.
        rewrite (proj1 (exact_point _ _ _) p _ hk),(proj1 (exact_point _ _ _) q _ hk). reflexivity. }
      pose proof (d _ _ pos hn h). discriminate.
    + exists (c 1). exact (proj1 (turn_law _ _ (proj1 r) _ q) (s _ hn)).
  - exists (c 0). exact (proj1 (turn_law _ _ (proj1 r) _ p) (s _ pos)).
Qed.

Theorem root_law : RootLaw.
Proof.
  intros n f hn r. destruct (start _ _ hn r) as [x [i [j w]]].
  destruct (exhaust n i j f x empty r w (blank_law _ _ (proj1 r))) as [k [hk e]].
  exact (transfer_bend _ _ _ _ (proj1 r) e (proj2 (fan_law _ _ _ _ _ (proj1 r) w) k hk)).
Qed.

Lemma signed n f (h : Allowed n f) x i (hi : i<n) :
    (rise n f x i=true <-> Higher n f x i) /\
    (rise n f x i=false <-> Lower n f x i).
Proof.
  pose proof (edge_law n f h x i hi) as e.
  unfold rise,Higher,Lower,ltN. unfold either,eqN,successor in e.
  rewrite Nat.ltb_lt,Nat.ltb_ge. lia.
Qed.

Lemma meets n i j f y (r : Runner n f) (w : Ways n f empty i j)
    (s : Spare n f y) (ne : different n y empty) : y i=true \/ y j=true.
Proof.
  destruct (exhaust _ _ _ _ _ _ r w s) as [k [b h]].
  assert (e : k<>i).
  { intro t. subst k. unfold same in h. rewrite fan_root in h.
    apply diff in ne. apply ne. apply point. intros l hl.
    symmetry. exact (proj1 (exact_point n _ _ ) h l hl). }
  pose proof (proj1 (exact_point _ _ _) h i (proj1 (proj1 w))) as u.
  pose proof (proj1 (exact_point _ _ _) h j (proj2 (proj1 w))) as v.
  destruct (proj2 (proj2 (fan_pivot _ _ _ _ _ _ (proj1 r) w b e))) as [g|g]; unfold empty in *.
  - left. rewrite <-u. destruct (Fan n f (fun _ => false) i j k i);congruence.
  - right. rewrite <-v. destruct (Fan n f (fun _ => false) i j k j);congruence.
Qed.

Lemma crossed n i j k l f (r : Runner n f)
    (a : Ways n f empty i j) (b : Ways n f empty k l) : i=k \/ j=l.
Proof.
  destruct (Nat.eq_dec i k);[now left|]. destruct (Nat.eq_dec j l);[now right|].
  assert (c : k<>l) by (unfold Ways,both,Higher,Lower,ltN in b;intro;subst;lia).
  pose proof (proj2 (square_law _ _ (proj1 r) empty k l
      (proj1 (proj1 b)) (proj2 (proj1 b)) (proj1 (proj2 b)) (proj2 (proj2 b)))) as h.
  assert (t : different n (face empty k l) empty).
  { apply diff. intro e. pose proof (proj1 (point _ _ _) e k (proj1 (proj1 b))) as eq.
    unfold face in eq. rewrite miss,tick in eq by assumption. discriminate. }
  assert (ik : i<>l) by (unfold Ways,both,Higher,Lower,ltN in a,b;intro;subst;lia).
  assert (jl : j<>k) by (unfold Ways,both,Higher,Lower,ltN in a,b;intro;subst;lia).
  destruct (meets _ _ _ _ _ r a (bent _ _ _ h) t) as [u|u];unfold face in u;
    rewrite !miss in u by assumption;discriminate.
Qed.

Theorem slope_law : SlopeLaw.
Proof.
  intros n f hn r. destruct (root_law _ _ hn r) as [i [j w]].
  pose proof (proj1 (proj1 w)) as hi. pose proof (proj2 (proj1 w)) as hj.
  pose proof (proj2 (proj1 (signed _ _ (proj1 r) _ _ hi)) (proj1 (proj2 w))) as si.
  pose proof (proj2 (proj2 (signed _ _ (proj1 r) _ _ hj)) (proj2 (proj2 w))) as sj.
  destruct (find_bit (fun k=>rise n f empty k && negb (Nat.eqb i k)) n) as [[k [hk e]]|none].
  - apply andb_true_iff in e. destruct e as [g h]. apply negb_true_iff in h.
    apply Nat.eqb_neq in h. pose proof (proj1 (proj1 (signed _ _ (proj1 r) _ _ hk)) g) as high.
    exists j,false. split;[assumption|]. intros l hl. unfold eqB,pickBit,sameN.
    destruct (Nat.eqb j l) eqn:p.
    + apply Nat.eqb_eq in p. now subst l.
    + apply Nat.eqb_neq in p.
      apply (proj2 (proj1 (signed _ _ (proj1 r) empty l hl))).
      destruct (polarity _ _ (proj1 r) empty l hl) as [yes|low];[assumption|].
      assert (v : Ways n f empty k l) by exact (conj (conj hk hl) (conj high low)).
      destruct (crossed _ _ _ _ _ _ r w v);contradiction.
  - exists i,true. split;[assumption|]. intros k hk. unfold eqB,pickBit,sameN.
    specialize (none k hk). destruct (Nat.eqb i k) eqn:p.
    + apply Nat.eqb_eq in p. now subst k.
    + destruct (rise n f empty k);[discriminate|reflexivity].
Qed.

Lemma unequal_slopes n i u v f b (r : Runner n f)
    (s : Slope n f i b) (p : Ways n f empty u v) : i=u \/ i=v.
Proof.
  destruct (Nat.eq_dec i u) as [x|x]; [now left|].
  destruct (Nat.eq_dec i v) as [y|y]; [now right|].
  pose proof (proj2 s u (proj1 (proj1 p))) as h.
  pose proof (proj2 s v (proj2 (proj1 p))) as k.
  pose proof (proj2 (proj1 (signed _ _ (proj1 r) empty _ (proj1 (proj1 p)))) (proj1 (proj2 p))) as a.
  pose proof (proj2 (proj2 (signed _ _ (proj1 r) empty _ (proj2 (proj1 p)))) (proj2 (proj2 p))) as c.
  unfold eqB,pickBit,sameN in h,k. rewrite (proj2 (Nat.eqb_neq _ _) x),a in h.
  rewrite (proj2 (Nat.eqb_neq _ _) y),c in k. congruence.
Qed.

Lemma outside n i f b (r : Runner n f) (s : Slope n f i b)
    (root : Bend n f empty) x (d : different n x empty) (p : x i=false) : ~Bend n f x.
Proof.
  intro h. destruct root as [u [v w]].
  destruct (exhaust n u v f empty x r w (bent _ _ _ h)) as [k [bk e]].
  destruct (Nat.eq_dec k u) as [z|z].
  - subst k. unfold same in e. rewrite fan_root in e. apply diff in d. apply d.
    apply point. intros j hj. symmetry. exact (proj1 (exact_point _ _ _) e j hj).
  - pose proof (eq_trans (proj1 (exact_point _ _ _) e i (proj1 s)) p) as xi.
    assert (ban : forall a b, Ways n f empty a b -> face empty a b i=false -> False).
    { intros a l c zero.
      assert (ne : a<>l) by (unfold Ways,both,Higher,Lower,ltN in c;intro;subst;lia).
      destruct (unequal_slopes _ _ _ _ _ _ r s c) as [q|q];subst i;unfold face in zero.
      - rewrite miss,tick in zero by assumption. discriminate.
      - rewrite tick,miss in zero by lia. discriminate. }
    destruct (polarity n f (proj1 r) empty k bk) as [up|dn].
    + rewrite (fan_left n k u v f empty z up) in xi.
      exact (ban k v (conj (conj bk (proj2 (proj1 w))) (conj up (proj2 (proj2 w)))) xi).
    + rewrite (fan_right n k u v f empty z dn) in xi.
      exact (ban u k (conj (conj (proj1 (proj1 w)) bk) (conj (proj1 (proj2 w)) dn)) xi).
Qed.

Lemma flat n f (h : Allowed n f) x (p : ~Bend n f x) j k (hj : j<n) (hk : k<n) :
    Height n f (flip x j)=Height n f (flip x k).
Proof.
  pose proof (edge_law n f h x j hj) as a. pose proof (edge_law n f h x k hk) as c.
  unfold either,eqN,successor in a,c.
  destruct (polarity _ _ h x j hj) as [u|u], (polarity _ _ h x k hk) as [v|v].
  - unfold Higher,ltN in u,v. lia.
  - elim (p (ex_intro _ j (ex_intro _ k (conj (conj hj hk) (conj u v))))).
  - elim (p (ex_intro _ k (ex_intro _ j (conj (conj hk hj) (conj v u))))).
  - unfold Lower,ltN in u,v. lia.
Qed.

Lemma removed x n i (hi : i<n) (v : x i=true) : count n x=S(count n (flip x i)).
Proof.
  assert (same : forall m, m<=i -> count m x=count m (flip x i)).
  { induction m as [|k ih]; intro l;[reflexivity|].
    cbn [count]. rewrite miss by lia. rewrite ih by lia. reflexivity. }
  induction n as [|n ih];[lia|].
  cbn [count]. destruct (Nat.eq_dec i n) as [u|u].
  - subst i. rewrite tick,v,same by lia. cbn [negb]. lia.
  - rewrite miss by lia. rewrite ih by lia. lia.
Qed.

Lemma without n x (d : different n x empty) : exists i,i<n /\ x i=true.
Proof.
  destruct (find_bit x n) as [yes|no];[assumption|].
  apply diff in d. elim d. now apply point.
Qed.

Lemma same_count n (x y : Seen) (p : forall j,j<n -> x j=y j) : count n x=count n y.
Proof.
  induction n as [|k ih];[reflexivity|]. cbn [count].
  rewrite (p k ltac:(lia)),ih by (intros;apply p;lia). reflexivity.
Qed.

Lemma unit_length n i (hi : i<n) : count n (atIndex i)=1.
Proof.
  rewrite (removed (atIndex i) n i hi ltac:(unfold atIndex;rewrite tick;reflexivity)).
  rewrite (same_count _ _ empty ltac:(intros;apply double_flip)),blank. reflexivity.
Qed.

Lemma base_height n f (a : Allowed n f) : Height n f empty=n.
Proof.
  pose proof (proj1 (proj1 (rule_law _ _) a)) as e.
  unfold Height,addN,double,subN. rewrite blank,e. unfold zero. lia.
Qed.

Lemma grant_bit n f (ok : Allowed n f) j (hj : j<n) :
    f (atIndex j)=mark (rise n f empty j).
Proof.
  pose proof (edge_law n f ok empty j hj) as h.
  unfold either,eqN,successor in h. unfold rise.
  rewrite (base_height _ _ ok) in h |- *.
  fold (atIndex j) in h |- *. unfold Height,addN,double,subN in h |- *.
  rewrite (unit_length n j hj) in h |- *.
  unfold mark. destruct (Nat.ltb n (n-1+(f (atIndex j)+f (atIndex j)))) eqn:p;
    [apply Nat.ltb_lt in p|apply Nat.ltb_ge in p];lia.
Qed.

Lemma single_iff i j n (hi : i<n) : same n (atIndex i) (atIndex j) <-> i=j.
Proof.
  split.
  - intro e. destruct (Nat.eq_dec i j) as [t|t];[assumption|].
    pose proof (proj1 (exact_point _ _ _) e i hi) as w. unfold atIndex in w.
    rewrite tick,miss in w by assumption. discriminate.
  - intro t. subst j. apply self_view.
Qed.

Lemma leaf_value n i j b (hi : i<n) (hj : j<n) :
    Policy n i b (atIndex j)=mark (pickBit (sameN i j) b (notB b)).
Proof.
  unfold Policy,edited,pickBit,sameN.
  destruct (Nat.eqb i j) eqn:eq.
  - apply Nat.eqb_eq in eq. subst j. now rewrite self_view.
  - apply Nat.eqb_neq in eq.
    destruct (sameView n (atIndex i) (atIndex j)) eqn:w.
    + elim (eq (proj1 (single_iff i j n hi) w)).
    + unfold Alternating. rewrite (unit_length _ _ hj). destruct b;reflexivity.
Qed.

Lemma same_total n x y (q : same n x y) : count n x=count n y.
Proof. exact (same_count n x y (proj1 (exact_point _ _ _) q)). Qed.

Lemma nonunit n i x (hi : i<n) (e : x i=false) : sameView n (atIndex i) x=false.
Proof.
  destruct (sameView n (atIndex i) x) eqn:p;[|reflexivity].
  pose proof (proj1 (exact_point _ _ _) p i hi) as u.
  unfold atIndex in u. rewrite tick,e in u. discriminate.
Qed.

Lemma unit_changed n i x (hi : i<n) (hx : count n x<>1) : sameView n (atIndex i) x=false.
Proof.
  destruct (sameView n (atIndex i) x) eqn:p;[|reflexivity].
  elim hx. now rewrite <- (same_total n _ _ p),unit_length.
Qed.

Lemma right_same n r x y (h : same n x y) :
    sameView n r x=sameView n r y.
Proof.
  pose proof (proj1 (exact_point _ _ _) h) as p.
  destruct (sameView n r x) eqn:q.
  - symmetry. apply exact_point. intros k b. rewrite <- p by assumption.
    exact (proj1 (exact_point _ _ _) q k b).
  - destruct (sameView n r y) eqn:s;[|reflexivity].
    exfalso. assert (sameView n r x=true).
    { apply exact_point. intros k b. rewrite p by assumption. exact (proj1 (exact_point _ _ _) s k b). }
    congruence.
Qed.

Lemma form n i f b (r : Runner n f) (s : Slope n f i b) (root : Bend n f empty) m :
    forall x,count n x<m -> f x=Policy n i b x.
Proof.
  pose proof (proj1 s) as hi.
  induction m as [|m ih]; intros x bound;[lia|].
  destruct (sameView n x empty) eqn:e.
  - assert (a : count n x=0) by (rewrite (same_total n _ _ e);apply blank).
    unfold Policy,edited. rewrite (unit_changed n i x hi ltac:(lia)).
    rewrite (stable _ _ (proj1 r) _ _ e),(proj1 (proj1 (rule_law _ _) (proj1 r))).
    unfold Alternating. rewrite a. destruct b;reflexivity.
  - assert (choose : exists j,j<n /\ x j=true /\ flip x j i=false).
    { destruct (x i) eqn:g.
      - exists i. rewrite tick,g. split; [exact hi|]. now split.
      - destruct (without _ _ e) as [j [hj v]]. exists j. split; [assumption|]. split; [assumption|].
        assert (t : i<>j) by congruence. now rewrite miss. }
    destruct choose as [j [hj [on rm]]]. set (y:=flip x j).
    assert (a : count n x=S (count n y)) by exact (removed x n j hj on).
    destruct (sameView n y empty) eqn:v.
    + assert (sub : same n x (atIndex j)).
      { apply exact_point. intros k hk. pose proof (proj1 (exact_point _ _ _) v k hk) as w.
        destruct (Nat.eq_dec k j) as [t|t].
        - subst k. unfold atIndex. now rewrite tick,on.
        - unfold y in w. rewrite miss in w by assumption.
          unfold atIndex. now rewrite miss by assumption. }
      assert (rule : Policy n i b x=Policy n i b (atIndex j)).
      { unfold Policy,edited,Alternating. now rewrite (right_same n _ _ _ sub),(same_total _ _ _ sub). }
      rewrite rule,(stable _ _ (proj1 r) _ _ sub),(grant_bit n f (proj1 r) j hj),
        (leaf_value n i j b hi hj),(proj2 s j hj). reflexivity.
    + destruct (without _ _ v) as [k [hk u]]. set (z:=flip y k).
      assert (step : count n y=S (count n z)) by exact (removed y n k hk u).
      pose proof (outside _ _ _ _ r s root y v rm) as w.
      assert (c : Height n f x=Height n f z).
      { unfold z. rewrite <- (flat _ _ (proj1 r) y w j k hj hk).
        apply (level _ _ (proj1 r)). intros. symmetry. apply double_flip. }
      pose proof (ih z ltac:(lia)) as v1.
      pose proof (count_le n x) as n1. pose proof (count_le n z) as n2.
      assert (u1 : sameView n (atIndex i) x=false) by (apply unit_changed;[assumption|lia]).
      assert (u2 : sameView n (atIndex i) z=false).
      { apply nonunit;[exact hi|]. unfold z. assert (i<>k) by (unfold y in u;congruence).
        now rewrite miss by assumption. }
      unfold Height,addN,subN,double in c.
      unfold Policy,edited in v1 |- *. rewrite u1. rewrite u2 in v1.
      unfold Alternating,addN,half in v1 |- *.
      pose proof (Nat.div_mod (count n x+mark (notB b)) 2 ltac:(lia)).
      pose proof (Nat.div_mod (count n z+mark (notB b)) 2 ltac:(lia)).
      pose proof (Nat.mod_upper_bound (count n x+mark (notB b)) 2 ltac:(lia)).
      pose proof (Nat.mod_upper_bound (count n z+mark (notB b)) 2 ltac:(lia)). lia.
Qed.

Theorem form_law : FormLaw.
Proof.
  intros n f i b hn r s x. exact (form _ _ _ _ r s (root_law _ _ hn r) _ x (Nat.lt_succ_diag_r _)).
Qed.

Lemma general_half m (v : m<=1) a b c (d : a<=b+c) :
    half (a+m)<=half (b+m)+c.
Proof.
  unfold half.
  pose proof (Nat.div_mod (a+m) 2 ltac:(lia)).
  pose proof (Nat.div_mod (b+m) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (a+m) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (b+m) 2 ltac:(lia)). lia.
Qed.

Lemma baseline n b : Allowed n (Alternating n b).
Proof.
  apply (proj2 (rule_law n _)). split.
  - unfold Alternating. rewrite blank. destruct b;reflexivity.
  - intros x y. pose proof (distance n x y).
    apply general_half; [destruct b;cbn [notB mark negb];lia|lia].
Qed.

Lemma template_band n b x :
    Height n (Alternating n b) x<=n+mark (notB b) /\
    n+mark (notB b)<=Height n (Alternating n b) x+1.
Proof.
  pose proof (count_le n x).
  unfold Height,subN,double,Alternating,addN,half.
  pose proof (Nat.div_mod (count n x+mark (notB b)) 2 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (count n x+mark (notB b)) 2 ltac:(lia)). lia.
Qed.

Theorem template_law : TemplateLaw.
Proof.
  intros n b. pose proof (baseline n b) as ok. split;[exact ok|].
  intros x root. apply (proj2 (unit_law _ _ ok _)).
  destruct (Nat.lt_ge_cases (Height n (Alternating n b) x) (n+mark (notB b))) as [low|high].
  - exists (S (Alternating n b x)). split;[right;reflexivity|].
    apply (up_edit _ _ _ ok root). intros k hk. pose proof (template_band n b (flip x k)).
    pose proof (edge_law _ _ ok x k hk). unfold Higher,ltN,either,eqN,successor in *. lia.
  - assert (p : forall k,k<n -> Lower n (Alternating n b) x k).
    { intros k hk. pose proof (template_band n b (flip x k)).
      pose proof (edge_law _ _ ok x k hk). unfold Lower,ltN,either,eqN,successor in *. lia. }
    destruct (down_edit _ _ _ ok root p) as [pos can].
    exists (Alternating n b x-1). split;[left;unfold eqN,successor;lia|exact can].
Qed.

Lemma ready n i b (hi : i<n) : Allowed n (Policy n i b).
Proof.
  pose proof (baseline n b) as ok.
  assert (root : different n (atIndex i) empty).
  { apply nonunit; [exact hi|reflexivity]. }
  assert (h : Height n (Alternating n b) (atIndex i)+1+mark b =
        n+1+mark (notB b)).
  { unfold Height,Alternating,addN,subN,double.
    rewrite (unit_length _ _ hi). destruct b.
    - change (n-1+(0+0)+1+1=n+1+0). lia.
    - change (n-1+(1+1)+1+0=n+1+1). lia. }
  destruct b.
  - assert (up : forall k,k<n -> Higher n (Alternating n true) (atIndex i) k).
    { intros k hk. pose proof (template_band n true (flip (atIndex i) k)) as band. cbn [mark notB negb] in band.
      pose proof (edge_law _ _ ok (atIndex i) k hk). unfold Higher,ltN,either,eqN,successor in *.
      change (Height n (Alternating n true) (atIndex i)+1+1=n+1+0) in h. lia. }
    pose proof (up_edit _ _ _ ok root up) as f.
    assert (a : Alternating n true (atIndex i)=0).
    { unfold Alternating. rewrite (unit_length _ _ hi). reflexivity. }
    rewrite a in f. exact f.
  - assert (dn : forall k,k<n -> Lower n (Alternating n false) (atIndex i) k).
    { intros k hk. pose proof (template_band n false (flip (atIndex i) k)) as band. cbn [mark notB negb] in band.
      pose proof (edge_law _ _ ok (atIndex i) k hk). unfold Lower,ltN,either,eqN,successor in *.
      change (Height n (Alternating n false) (atIndex i)+1+0=n+1+1) in h. lia. }
    pose proof (proj2 (down_edit _ _ _ ok root dn)) as f.
    assert (a : Alternating n false (atIndex i)=1).
    { unfold Alternating. rewrite (unit_length _ _ hi). reflexivity. }
    rewrite a in f. exact f.
Qed.

Lemma sloped n i b (hi : i<n) : Slope n (Policy n i b) i b.
Proof.
  split;[exact hi|]. intros j hj.
  pose proof (eq_trans (eq_sym (grant_bit n _ (ready n i b hi) j hj)) (leaf_value n i j b hi hj)) as e.
  unfold eqB. destruct (rise n (Policy n i b) empty j),(pickBit (sameN i j) b (notB b));
    first [reflexivity|discriminate].
Qed.

Lemma root_bends n i b a (hn : 2<=n) (ok : Allowed n a) (s : Slope n a i b) :
    Bend n a empty.
Proof.
  pose proof (proj1 s) as hi.
  assert (sel : exists j,j<n /\ i<>j).
  { destruct (Nat.eq_dec i 0); [exists 1|exists 0];lia. }
  destruct sel as [j [hj ne]].
  pose proof (proj2 s i hi) as p. pose proof (proj2 s j hj) as q.
  unfold eqB,pickBit,sameN in p,q. rewrite Nat.eqb_refl in p.
  rewrite (proj2 (Nat.eqb_neq _ _) ne) in q.
  destruct b.
  - exists i,j. exact (conj (conj hi hj) (conj (proj1 (proj1 (signed _ _ ok _ _ hi)) p)
      (proj1 (proj2 (signed _ _ ok _ _ hj)) q))).
  - exists j,i. exact (conj (conj hj hi) (conj (proj1 (proj1 (signed _ _ ok _ _ hj)) q)
      (proj1 (proj2 (signed _ _ ok _ _ hi)) p))).
Qed.

Lemma lower_star n i (hn : 2<=n) (hi : i<n) b j (hj : j<n) :
    Bend n (Policy n i b) (flip (atIndex i) j).
Proof.
  pose proof (ready n i b hi) as ok. pose proof (sloped n i b hi) as s.
  destruct (Nat.eq_dec i j) as [eq|ne].
  - subst j.
    assert (z : same n empty (flip (atIndex i) i)).
    { apply exact_point. intros k hk. symmetry. apply double_flip. }
    exact (transfer_bend _ _ _ _ ok z (root_bends _ _ _ _ hn ok s)).
  - pose proof (proj2 s i hi) as a. pose proof (proj2 s j hj) as d.
    unfold eqB,pickBit,sameN in a,d. rewrite Nat.eqb_refl in a.
    rewrite (proj2 (Nat.eqb_neq _ _) ne) in d. destruct b.
    + exact (proj2 (square_law _ _ ok empty i j hi hj (proj1 (proj1 (signed _ _ ok _ _ hi)) a)
        (proj1 (proj2 (signed _ _ ok _ _ hj)) d))).
    + exact (other_way _ _ _ j i ok hj hi (proj1 (proj1 (signed _ _ ok _ _ hj)) d)
        (proj1 (proj2 (signed _ _ ok _ _ hi)) a)).
Qed.

Lemma star_cover n i (hi : i<n) b x (e : Spare n (Policy n i b) x) :
    exists j,j<n /\ same n x (flip (atIndex i) j).
Proof.
  destruct (sameView n x empty) eqn:u.
  - exists i. split;[exact hi|]. apply exact_point. intros k hk.
    rewrite (proj1 (exact_point _ _ _) u k hk). symmetry. apply double_flip.
  - pose proof (proj1 (turn_law _ _ (ready n i b hi) _ u) e) as bend.
    destruct (find_bit (fun j=>sameView n x (flip (atIndex i) j)) n) as [t|no];[exact t|].
    assert (bound : forall j, j<n -> Height n (Policy n i b) (flip x j)<=n+mark (notB b) /\
        n+mark (notB b)<=Height n (Policy n i b) (flip x j)+1).
    { intros j hj. assert (wrong : sameView n (atIndex i) (flip x j)=false).
      { destruct (sameView n (atIndex i) (flip x j)) eqn:p;[|reflexivity].
        assert (q : sameView n x (flip (atIndex i) j)=true).
        { apply exact_point. intros k hk.
          rewrite <- (double_flip x j k) at 1.
          symmetry. exact (proj1 (exact_point _ _ _) (same_corner _ _ _ p j) _ hk). }
        rewrite (no j hj) in q. discriminate. }
      assert (t : Height n (Policy n i b) (flip x j)=Height n (Alternating n b) (flip x j)).
      { unfold Height,Policy,edited. now rewrite wrong. }
      rewrite t. apply template_band. }
    destruct bend as [j [k [[hj hk] [a d]]]].
    pose proof (bound j hj). pose proof (bound k hk).
    unfold Higher,Lower,ltN in a,d. lia.
Qed.

Theorem build_law : BuildLaw.
Proof.
  intros n i b hn hi.
  pose proof (ready n i b hi) as ok. pose proof (sloped n i b hi) as s.
  destruct (root_bends _ _ _ _ hn ok s) as [u [v d]].
  destruct (fan_law _ _ _ _ _ ok d) as [apart turn].
  split;[|exact s]. split;[exact ok|]. split.
  - exists (Fan n (Policy n i b) empty u v). split;[exact apart|].
    intros k hk. exact (bent _ _ _ (turn k hk)).
  - intros [w [dis omitted]].
    set (r:=fun k=>locate (fun j=>sameView n (w k) (flip (atIndex i) j)) n).
    assert (spec : forall k,k<successor n -> r k<n /\ same n (w k) (flip (atIndex i) (r k))).
    { intros k h. exact (locate_spec (fun j=>sameView n (w k) (flip (atIndex i) j)) n
        (star_cover _ _ hi b _ (omitted k h))). }
    apply (Nat.nle_succ_diag_l n). apply (proj1 (capacity_law (S n) n)).
    exists r. split; [intros k l; exact (proj1 (spec k l))|].
    apply (proj2 (label_law _ _)). intros j k a g e.
    apply (dis j k a g). apply exact_point. intros m y.
    pose proof (proj2 (spec j a)) as eq. rewrite e in eq.
    rewrite (proj1 (exact_point _ _ _) eq m y),(proj1 (exact_point _ _ _) (proj2 (spec k g)) m y).
    reflexivity.
Qed.

Lemma span n x y (d : Dist n x y=1) : exists j,j<n /\ same n x (flip y j).
Proof.
  assert (b : different n x y) by (apply diff;lia).
  destruct (witness _ _ _ b) as [j [h k]].
  pose proof (one_step _ _ _ j h k).
  assert (t : same n (flip x j) y) by (apply exact_point;apply point;lia).
  pose proof (same_corner _ _ _ t j) as u.
  exists j. split;[exact h|]. apply exact_point. intros m e.
  rewrite <- (proj1 (exact_point _ _ _) u m e). symmetry. apply double_flip.
Qed.

Theorem star_law : StarLaw.
Proof.
  intros n i b hn hi x. split.
  - intro p. destruct (star_cover _ _ hi b x p) as [j [h e]].
    pose proof (proj1 (exact_point _ _ _) e) as t.
    assert (q : forall k,k<=n -> Dist k x (atIndex i)=Dist k (flip (atIndex i) j) (atIndex i)).
    { induction k as [|k ih];intro l;[reflexivity|].
      rewrite !dist_step,ih by lia. rewrite (t k ltac:(lia)). reflexivity. }
    rewrite (q n ltac:(lia)). apply along. exact h.
  - intro d. destruct (span _ _ _ d) as [j [h e]].
    assert (u : same n (flip (atIndex i) j) x).
    { apply exact_point. intros k w. symmetry. exact (proj1 (exact_point _ _ _) e k w). }
    exact (bent _ _ _ (transfer_bend _ _ _ _ (ready _ _ b hi) u (lower_star _ _ hn hi b j h))).
Qed.

Theorem index_law : IndexLaw.
Proof.
  intros n i j b c hn hi hj. change (3<=n) in hn.
  assert (w : 2<=n) by lia. split.
  - intro e. destruct (Nat.eq_dec i j) as [t|ne];[exact t|].
    assert (a : exists k,k<n /\ k<>i /\ k<>j).
    { destruct (Nat.eq_dec 0 i); destruct (Nat.eq_dec 0 j);
        destruct (Nat.eq_dec 1 i);destruct (Nat.eq_dec 1 j);
        first [exists 0;lia|exists 1;lia|exists 2;lia]. }
    destruct a as [k [hk [ki kj]]].
    set (x:=flip (atIndex i) k).
    assert (s : Spare n (Policy n i b) x) by exact (bent _ _ _ (lower_star _ _ w hi b k hk)).
    destruct (star_cover _ _ hj c x (proj1 (e _) s)) as [l [_ m]].
    pose proof (proj1 (exact_point _ _ _) m i hi) as qi.
    pose proof (proj1 (exact_point _ _ _) m k hk) as qk.
    unfold x,atIndex in qi,qk. destruct (Nat.eq_dec l i) as [p|p].
    + subst l. rewrite tick,!miss in qk by lia. discriminate.
    + rewrite !miss in qi by lia. rewrite tick in qi. rewrite !miss in qi by lia. discriminate.
  - intro e. unfold eqN in e. subst j. intro x.
    exact (iff_trans (star_law n i b w hi x) (iff_sym (star_law n i c w hi x))).
Qed.

Theorem read_law : ReadLaw.
Proof.
  intros n i b c j hi hj. unfold iffP,eqN,eqB.
  rewrite (leaf_value _ _ _ b hi hj),(leaf_value _ _ _ c hi hj).
  destruct b,c,(sameN i j);split;intro h;first [reflexivity|discriminate].
Qed.

Theorem two_law : TwoLaw.
Proof.
  split; intro x; unfold eqN,Policy,edited,sameView,gap,Alternating,addN,half,
    two,zero,one,lit,off,atIndex,flip,empty,mark,notB;cbn [count];
    destruct (x 0),(x 1);reflexivity.
Qed.

Lemma matches_spare n f g (eq : Matches f g) x : Spare n f x -> Spare n g x.
Proof.
  intros s [a [good [ne same]]]. apply s. exists a. split;[exact good|]. split.
  - unfold neN. rewrite (eq x). exact ne.
  - intros y t. rewrite (eq y). exact (same y t).
Qed.

Lemma stash n f g (eq : Matches f g) count : AtLeast n f count -> AtLeast n g count.
Proof.
  intros [p [d e]]. exists p. split;[exact d|].
  intros i hi. exact (matches_spare n f g eq _ (e i hi)).
Qed.

Theorem exact_law : ExactLaw.
Proof.
  intros n f hn. split.
  - intro r. destruct (slope_law n f hn r) as [i [b s]].
    exists i,b. exact (conj (proj1 s) (form_law n f i b hn r s)).
  - intros [i [b [hi m]]].
    assert (r : Matches (Policy n i b) f) by (intro x;symmetry;apply m).
    destruct (proj1 (build_law n i b hn hi)) as [ok [w e]].
    split.
    + apply (proj2 (rule_law n f)).
      destruct (proj1 (rule_law _ _) ok) as [z h]. split.
      * rewrite (m empty). exact z.
      * intros x y. rewrite (m x),(m y). apply h.
    + exact (conj (stash _ _ _ r _ w) (fun b => e (stash n _ _ m _ b))).
Qed.

Theorem reveal_law : RevealLaw.
Proof.
  intros n f g j hn hj r t signs one.
  assert (w : 2<=n) by (change (3<=n) in hn;lia).
  destruct (proj1 (exact_law _ _ w) r) as [i [b [hi e]]].
  destruct (proj1 (exact_law _ _ w) t) as [k [c [hk u]]].
  assert (ef : Matches (Policy n i b) f) by (intro x;symmetry;apply e).
  assert (eg : Matches (Policy n k c) g) by (intro x;symmetry;apply u).
  assert (bothsets : Footprint n (Policy n i b) (Policy n k c)).
  { intro x. split.
    - intro a. apply (matches_spare n _ _ u x). apply (proj1 (signs x)). exact (matches_spare n _ _ ef _ a).
    - intro a. apply (matches_spare n _ _ e x). apply (proj2 (signs x)). exact (matches_spare n _ _ eg _ a). }
  pose proof (proj1 (index_law n i k b c hn hi hk) bothsets) as same.
  unfold eqN in same. subst k. rewrite (e _),(u _) in one.
  pose proof (proj1 (read_law n i b c j hi hj) one) as bc.
  unfold eqB in bc. subst c. intro x. rewrite (e _),(u _). reflexivity.
Qed.
