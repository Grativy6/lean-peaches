From Stdlib Require Import Arith Bool Lia.
Require Import Verdict.
Definition mark (i j:nat) := if j =? i then 1 else 0.
Definition pass s i := log (fun j=>yes s j+mark i j) (no s).
Definition miss s i := log (yes s) (fun j=>no s j+mark i j).
Definition debt n b s := total n (fun i=>S b-yes s i).
Definition remaining n a b s := a-total n (no s)+debt n b s.
Fixpoint Can n a b s k :=
 match k with
 | O => ~Both n a b s
 | S d => ~Both n a b s \/ exists i, i<n /\ Can n a b (pass s i) d /\ Can n a b (miss s i) d
 end.

Lemma debt_cases n b s :
 (debt n b s=0 /\ Covered n b s) \/ (0<debt n b s /\ exists i,i<n /\ yes s i<=b).
Proof.
 unfold debt. induction n.
 - left; split; [reflexivity|]. intros i h; lia.
 - cbn [total]. destruct IHn as [[Z C]|[P [i [I U]]]].
   + destruct (le_lt_dec (yes s n) b).
     * right. split; [lia|exists n; lia].
     * left. split; [lia|]. intros i I. destruct (Nat.eq_dec i n); [subst;assumption|apply C; lia].
   + right. split; [lia|exists i; lia].
Qed.
Lemma live_iff n a b s : Both n a b s <-> total n (no s)<=a /\ 0<debt n b s.
Proof.
 split.
 - intros [[w [W F]] [u [U L]]]. split; [now apply (able_bound n a b s w)|].
   destruct (debt_cases n b s) as [[_ C]|[P _]]; [exfalso;apply L; eapply forced; eauto|assumption].
 - intros [T D]. split.
   + exists (fun _=>true). split; [now apply perfect|intros i _; reflexivity].
   + destruct (debt_cases n b s) as [[Z _]|[_ [i [I U]]]]; [lia|]. exact (rival n a b s i I T U).
Qed.
Lemma split_dec n a b s : {Both n a b s}+{~Both n a b s}.
Proof.
 destruct (le_dec (total n (no s)) a), (lt_dec 0 (debt n b s));
   [left|right|right|right]; rewrite live_iff; lia.
Qed.
Lemma add_total n f g : total n (fun i=> f i+g i)=total n f+total n g.
Proof. induction n; cbn [total]; lia. Qed.
Lemma miss_count n s i : i<n -> total n (no (miss s i)) = total n (no s)+1.
Proof.
 intro I. cbn. rewrite add_total; unfold mark.
 rewrite (single n i (fun _=>1)),(proj2 (Nat.ltb_lt _ _) I). reflexivity.
Qed.
Lemma pass_cost n b s i : i<n ->
 debt n b (pass s i)+(if yes s i <=? b then 1 else 0)=debt n b s.
Proof.
 intro I. unfold debt. set (f:=fun j=>if yes s j <=? b then 1 else 0).
 pose proof (single n i f) as E. rewrite (proj2 (Nat.ltb_lt _ _) I) in E.
 change (total n (fun j=>S b-yes (pass s i) j)+f i=total n (fun j=>S b-yes s j)). rewrite <-E,<-add_total. apply same.
 intros j _. unfold pass,f,mark; cbn [yes]. destruct (j =? i); [|lia].
 destruct (yes s j <=? b) eqn:C; [apply Nat.leb_le in C|apply Nat.leb_gt in C]; lia.
Qed.
Lemma stop n a b s k : ~Both n a b s -> Can n a b s k.
Proof. destruct k; cbn [Can]; auto. Qed.
Lemma lower n a b s k : Can n a b s k -> Both n a b s -> remaining n a b s<=k.
Proof.
 revert s. induction k as [|k IH]; intros s Strategy BothNow; cbn [Can] in Strategy; [contradiction|].
 destruct Strategy as [N|[i [I [P M]]]]; [contradiction|].
 apply live_iff in BothNow as [C D]. unfold remaining.
 destruct (lt_dec (total n (no s)) a) as [spare|tight].
 - pose proof (miss_count n s i I) as count.
   assert (live: Both n a b (miss s i)) by (apply live_iff; split; [lia|exact D]).
   specialize (IH _ M live). unfold remaining in IH. rewrite count in IH.
   change (debt n b (miss s i)) with (debt n b s) in IH. lia.
 - pose proof (pass_cost n b s i I) as cost.
   assert (loss: debt n b s<=debt n b (pass s i)+1) by (destruct (yes s i <=? b);lia).
   destruct (lt_dec 0 (debt n b (pass s i))) as [more|done]; [|lia].
   assert (live: Both n a b (pass s i)) by (apply live_iff; split; assumption).
   specialize (IH _ P live). unfold remaining in IH. cbn [pass no] in IH. lia.
Qed.
Lemma upper n a b s k : (Both n a b s -> remaining n a b s<=k) -> Can n a b s k.
Proof.
 revert s. induction k as [|k IH]; intros s bound.
 - cbn [Can]. intro L. specialize (bound L). apply live_iff in L. unfold remaining in bound. lia.
 - destruct (split_dec n a b s) as [L|stopNow]; [|apply stop;assumption].
   specialize (bound L). apply live_iff in L. unfold remaining in bound.
   destruct (debt_cases n b s) as [[Z C]|[_ [i [I U]]]]; [lia|].
   right. exists i. split; [exact I|]. split; apply IH; intro child; unfold remaining.
   + pose proof (pass_cost n b s i I) as cost. rewrite (proj2 (Nat.leb_le _ _) U) in cost.
     cbn [pass no]. lia.
   + apply live_iff in child. rewrite (miss_count n s i I) in child |- *.
     change (debt n b (miss s i)) with (debt n b s). lia.
Qed.
Theorem cost_iff n a b s k : Can n a b s k <-> (Both n a b s -> remaining n a b s<=k).
Proof. split; [apply lower|apply upper]. Qed.
