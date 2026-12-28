From Stdlib Require Import Arith List Lia.
Require Import LastCrate Diamond.
Definition allowed d n x z y r:=
 feasible d x y /\ valid n d z r /\ length x-length y+gaps r<=d.
Definition tells d n (tag:Book->Batch->nat):=
 forall x z a b y r, allowed d n x z y r->allowed d n a b y r->tag x z=tag a b->
 ((x=y<->a=y) /\ (hidden z r<->hidden b r)).
Definition basic d n m:=
 exists tag:Book->Batch->nat,(forall x z,tag x z<m) /\ tells d n tag.
Definition works d n m:=
 exists tag:Book->Batch->nat,(forall x z,tag x z<m) /\
 forall x z a b y r, allowed d n x z y r->allowed d n a b y r->tag x z=tag a b->
 ((x=y<->a=y) /\ (hidden z r<->hidden b r) /\ (raised z r<->raised b r)).
Theorem original n m:works 4 n m<->SharedFour n m.
Proof. reflexivity. Qed.
Theorem forgetRate d n m(h:works d n m):basic d n m.
Proof.
 destruct h as[tag [cap ok]]. exists tag. split;[exact cap|].
 intros x z a b y r l u same. destruct(ok _ _ _ _ _ _ l u same)as[p [q _]];auto.
Qed.

Theorem common d n i j(le:i<=j)(cap:j<height d n):
 exists r,valid n d(stair n i)r /\ valid n d(stair n j)r /\
   gaps r=j-i /\ ((hidden(stair n i)r<->hidden(stair n j)r)->i=j).
Proof.
 assert(h:j<LastCrate.width n d)by(unfold height in cap;unfold LastCrate.width;lia).
 destruct(ascending n d i j le h)as[p [q e]].
 destruct(fields n i j)as[_ [_ g]]. exists(shared n i j);auto.
Qed.
Lemma keepBudget d i j (le:i<=j)(cap:j-i<=d):feasible d(ledger j)(ledger i).
Proof.
 destruct(keep_ledger j i j le(Nat.le_refl j))as[a [b _]].
 split;[exact a|split;[exact b|rewrite !ledger_length;lia]].
Qed.
Definition key (tag:Book->Batch->nat)n(p:nat*nat):=tag(ledger(fst p))(stair n(snd p)).
Theorem conflict d n tag(ok:tells d n tag)(u v:nat*nat)(le:snd u<=snd v)
 (cap:snd v<height d n)(dist:gap(fst u)(fst v)+gap(snd u)(snd v)<S d)
 (same:key tag n u=key tag n v):u=v.
Proof.
 destruct u as[x i],v as[a j]. cbn[key fst snd]in *.
 unfold gap in dist.
 destruct(common _ _ _ _ le cap)as[r [t [u [g diff]]]].
 set(y:=ledger(Nat.min x a)).
 assert(left:allowed d n(ledger x)(stair n i)y r).
 { unfold allowed,y;split;[apply keepBudget;lia|].
   split;[exact t|rewrite !ledger_length;lia]. }
 assert(right:allowed d n(ledger a)(stair n j)y r).
 { unfold allowed,y;split;[apply keepBudget;lia|].
   split;[exact u|rewrite !ledger_length;lia]. }
 destruct(ok _ _ _ _ _ _ left right same)as[books trial].
 apply diff in trial;subst j. unfold y in books.
 destruct(Nat.le_ge_cases x a)as[l|l].
 - rewrite Nat.min_l in books by lia. pose proof(proj1 books eq_refl)as e.
   apply(f_equal (@length nat))in e;rewrite !ledger_length in e. now subst.
 - rewrite Nat.min_r in books by lia. pose proof(proj2 books eq_refl)as e.
   apply(f_equal (@length nat))in e;rewrite !ledger_length in e. now subst.
Qed.

Theorem lower d n m(h:basic d n m):price d n<=m.
Proof.
 destruct h as[tag [fit ok]].
 assert(cap:height d n<=S d)by(unfold height;lia).
 unfold price. apply(fit_count _ _ (fun i=>key tag n(point (S d)(height d n)i))).
 - intros i _;apply fit.
 - intros i j li lj same.
   destruct(counted _ _ _ cap li)as[hi [di _]].
   destruct(counted _ _ _ cap lj)as[hj [dj _]].
   apply(distinct _ _ _ _ cap li lj).
   destruct(Nat.le_ge_cases(snd(point (S d)(height d n)i))(snd(point (S d)(height d n)j)))as[l|l].
   + exact(conflict _ _ _ ok _ _ l hj(near _ _ _ _ _ _ di dj)same).
   + symmetry;exact(conflict _ _ _ ok _ _ l hi(near _ _ _ _ _ _ dj di)(eq_sym same)).
Qed.
