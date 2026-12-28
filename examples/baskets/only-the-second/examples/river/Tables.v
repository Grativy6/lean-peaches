From Stdlib Require Import Arith Bool Lia List Sorting.Permutation.
Import ListNotations.
Require Import BlindTables SecondPeak.

Definition ticket (v s odds:Row) (m stock h j top second g cap:nat) (ready:bool) : Prop :=
    Works v /\ high v=h /\ below v h=j /\ hits v h=top /\ hits v j=second /\ divisor v=g /\
    ReadScale v=m /\ GridRead v=m /\
    Origin (Partner m) s v /\ sameBag (Factors v) s /\ map (fun a=>2*a-1) s=odds /\
    Quote v=cap /\ (Serves v stock <-> ready=true).

Lemma showYes (v s odds:Row) (m stock h j top second g cap:nat) (ready:bool)
    (sc:timesAll (Partner m)=m)
    (len:(longEnough (Partner m) && longEnough s) = true)
    (side:(atLeast (length s) 3 && oddN (length s))=true)
    (env:bagTest v (Sheet true m s)=true)
    (hi:high v=h) (mid:below v h=j) (a:hits v h=top) (b:hits v j=second)
    (grid:divisor v=g) (raw:map (fun x=>2*x-1) s=odds)
    (d:Drawers (Partner m) s=cap) (k:atLeast 1 (total (Partner m))=true)
    (report:atLeast stock cap=ready) :
    ticket v s odds m stock h j top second g cap ready.
Proof.
  apply andb_true_iff in len,side. unfold atLeast in side,k,report. apply Nat.leb_le in k.
  destruct side as [lower odd]. apply Nat.leb_le in lower.
  assert (o:Origin (Partner m) s v).
  { split;[apply valid_rows;tauto|]. rewrite sc. apply equality_law,env. }
  assert (w:Works v) by (exists (Partner m),s;exact o).
  destruct (necessity_law _ _ _ o) as [r p]. unfold RunNames.eqN in r.
  assert (q:Quote v=cap).
  { rewrite <-d. symmetry. exact (proj2 (proj2 (floor_law _ _ _ o)) k). }
  assert (e:GridRead v=m).
  { assert (f:Admits (timesAll (Partner m)) s v).
    { split;[exact (proj2 (width_law _ _ (proj1 o)))|].
      split;[change (0<length s);lia|exact (proj2 o)]. }
    exact (eq_trans (second_law _ _ _ f) sc). }
  unfold ticket. split;[exact w|]. split;[exact hi|]. split;[exact mid|]. split;[exact a|].
  split;[exact b|]. split;[exact grid|]. split;[exact (eq_trans (eq_sym r) sc)|].
  split;[exact e|]. split;[exact o|]. split;[apply Permutation_sym,p|].
  split;[exact raw|]. split;[exact q|].
  rewrite <- report,Nat.leb_le,<-q. exact (budget_law _ _ w).
Qed.

Lemma showNo (v:Row) (h:Confirm v=false) : ~ Works v.
Proof. apply no_law,h. Qed.
Definition mail0 : Row := [16;16;88;88;88;88;160;160;160;160;216;216;216;216;256;256;256;256;280;280;280;280;288;288].
Definition factors0 : Row := [2;11;11].
Definition odd0 : Row := [3;21;21].
Theorem case_0 : ticket mail0 factors0 odd0 8 51 288 280 2 4 8 59 false.
Proof. exact (showYes mail0 factors0 odd0 8 51 288 280 2 4 8 59 false eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). Qed.
