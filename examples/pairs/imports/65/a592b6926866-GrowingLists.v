From Stdlib Require Import List Arith PeanoNat Bool Lia.
Require Import FirstCatch PrimeWalk.
Import ListNotations.
Require Import PrimeClasses.
Require Import ColumnCover PanelMenus.

Definition optimum n k xs := NoDup xs /\ B.least n k xs.
Definition grows (D:nat->list nat) := forall i j, i<=j -> incl (D i) (D j).
Definition chain n := exists D, grows D /\ forall k,optimum n k (D k).

Lemma monotone n k i xs : B.serves n (k+i) xs -> B.serves n k xs.
Proof. intros A I [a b];apply A;split;[lia|easy]. Qed.
Lemma full n ps f (red:reduction n ps f) k : B.serves n k ps.
Proof.
  intros I h m. destruct (insidePool _ _ _ red _ _ h m) as [p [a b]].
  exists p;split;[easy|split;[apply (proj1 red);easy|easy]].
Qed.
Lemma contained b (ps:list nat) : incl (firstn b ps) ps.
Proof.
  intros p h;rewrite <-(firstn_skipn b ps);apply in_or_app;auto.
Qed.
Lemma pieces a b (ps:list nat) (le:a<=b) : incl (firstn a ps) (firstn b ps).
Proof.
  pose proof (contained a (firstn b ps)) as h. rewrite firstn_firstn,Nat.min_l in h by lia;exact h.
Qed.
Lemma distinct_prefix ps b : NoDup ps -> @NoDup nat (firstn b ps).
Proof.
  intro h. apply (NoDup_app_remove_r _ (skipn b ps));rewrite firstn_skipn;easy.
Qed.
Fixpoint unique (ps:list nat) := match ps with
  | []=>true | p::tail => negb (occurs p tail) && unique tail end.
Lemma unique_list ps : unique ps=true -> NoDup ps.
Proof.
  induction ps as [|p ps IH];[constructor|]. cbn [unique];rewrite andb_true_iff,negb_true_iff.
  intros [a b];constructor;[rewrite <-membership;congruence|auto].
Qed.

Definition stepData := (nat*family)%type.
Definition proposal := (list nat*list stepData*family)%type.
Fixpoint steps n ps C k last (path:list stepData) final :=
  match path with
  | []=>witness n k ps (length ps) final
  | (b,tests)::tail=>
    (last<=?b) && (b<=?length ps) && protects k ps C (firstn b ps) &&
      witness n k ps b tests && steps n ps C (S k) b tail final
  end.

Lemma extensions n ps f (h:n<=820) (red:reduction n ps f) (nd:NoDup ps) path final k a
    (test:steps n ps (classes n ps) k a path final=true) :
    exists D,grows D /\ (forall i,incl (firstn a ps) (D i)) /\
      forall i,optimum n (k+i) (D i).
Proof.
  revert k a test. induction path as [|[b tests] tail IH];intros k a test.
  - exists (fun _=>ps).
    split;[intros i j _;apply incl_refl|split;[intro;apply contained|]].
    intro i;split;[easy|split;[apply (full _ _ _ red)|]].
    intros S0 _ srv. exact (minimum n k ps f _ final S0 h red test (monotone _ _ _ _ srv)).
  - cbn [steps] in test. rewrite !andb_true_iff,!Nat.leb_le in test.
    destruct test as [[[[u v] A] B0] T].
    destruct (IH _ _ T) as [D [inc [prefix opt]]].
    exists (fun i=>match i with 0=>firstn b ps | S j=>D j end).
    split.
    + intros [|i] [|j] e;[apply incl_refl|apply prefix|lia|apply inc;lia].
    + split.
      * intros [|i];[apply pieces;easy|eapply incl_tran;[apply pieces;exact u|apply prefix]].
      * intros [|i].
        -- rewrite Nat.add_0_r. split;[apply distinct_prefix;easy|split].
           ++ exact (protects_ok _ _ _ _ _ red h (contained _ _) A).
           ++ intros S0 _ srv. rewrite length_firstn,Nat.min_l by lia.
              exact (minimum _ _ _ _ _ _ _ h red B0 srv).
        -- replace (k+S i) with (S k+i) by lia;exact (opt i).
Qed.

Definition verify n (data:proposal) :=
  let '(ps,path,final):=data in let C:=classes n ps in
  unique ps && checkPool n ps C && steps n ps C 0 0 path final.
Theorem accept n data (small:n<=820) (T:verify n data=true) : chain n.
Proof.
  destruct data as [[ps path] final]. unfold verify in T.
  rewrite !andb_true_iff in T. destruct T as [[a b] c].
  destruct (pool_ok n ps small b) as [f red].
  destruct (extensions _ _ _ small red (unique_list _ a) _ _ _ _ c) as [D [inc [_ e]]].
  exists D;split;[easy|exact e].
Qed.
Fixpoint bulk n rows := match rows with
  | []=>true
  | row::xs=>verify n row && bulk (S n) xs end.
Lemma from_block n rows m (low:n<=m) (top:m<n+length rows) (bound:m<=820)
    (checked:bulk n rows=true) : chain m.
Proof.
  revert n low top checked. induction rows;intros n l t H;[cbn [length] in t;lia|].
  cbn [bulk] in H;apply andb_true_iff in H. cbn [length] in t.
  destruct (Nat.eq_dec n m);[subst;exact (accept _ _ bound (proj1 H))|].
  apply IHrows with (n:=S n);[lia|lia|easy].
Qed.
