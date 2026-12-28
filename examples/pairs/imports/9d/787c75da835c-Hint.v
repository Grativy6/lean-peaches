From Stdlib Require Import List Bool Arith PeanoNat Lia.
Require Import SignalTable ExchangeRule.
Import ListNotations.

Definition Hint := nat->bool.
Definition Tag := bool->nat->nat.
Definition use (h:Hint) (f:Tag) : Code := fun k=>f (h k).
Definition bounded m (f:Tag) := forall c b,f c b<m.
Definition repeats p (f:Tag) := forall c b,f c (b+p)=f c b.
Definition may u h m := exists f,bounded m f /\ answers u (use h f).
Definition clock u h m p := exists f,bounded m f /\ answers u (use h f) /\ repeats p f.
Definition shared m := exists g:nat->nat,(forall b,g b<m) /\ answers known (fun _=>g).
Definition input (h:Hint) := h 11<>h 46 \/ (h 11<>h 14 /\ h 11<>h 29).
Definition plain (h:Hint) := h 11<>h 14 /\ h 27<>h 29 /\ h 91<>h 123.
Definition repeatable (h:Hint) := plain h /\ h 14<>h 46.
Definition economical (h:Hint) := repeatable h /\ h 14<>h 91.
Definition whereAt (h:Hint) (k:nat) := xorb (h k) (h 11).
Definition layout (r s t u v w:bool) : Hint :=
  fun k=>match k with 14=>r|27=>s|29=>t|46=>u|91=>v|123=>w|_=>false end.
Definition shape h := layout (whereAt h 14) (whereAt h 27) (whereAt h 29)
  (whereAt h 46) (whereAt h 91) (whereAt h 123).
Definition change (h:Hint) (f:Tag) : Tag := fun c=>f (xorb c (h 11)).
Lemma repr h k : seven k -> shape h k=whereAt h k.
Proof.
  unfold seven,keys. cbn [In]. intros [<-|[<-|[<-|[<-|[<-|[<-|[<-|F]]]]]]];try easy.
  change (false=xorb (h 11) (h 11)). destruct (h 11);easy.
Qed.
Lemma switch u h f : answers u (use (shape h) f) -> answers u (use h (change h f)).
Proof.
  intros [g G]. exists g. intros k K b j. unfold use,change.
  specialize (G k K b j). unfold use in G. rewrite (repr _ _ K) in G;easy.
Qed.
Lemma same_size m h f : bounded m f -> bounded m (change h f).
Proof. intros B c b. apply B. Qed.
Lemma same_period p h f : repeats p f -> repeats p (change h f).
Proof. intros B c b. apply B. Qed.
Lemma pull u h m : may u (shape h) m -> may u h m.
Proof. intros [f [L T]]. exists (change h f);split;auto using same_size,switch. Qed.
Lemma roll u h m p : clock u (shape h) m p -> clock u h m p.
Proof.
  intros [f [L [T M]]]. exists (change h f);repeat split;auto using same_size,switch,same_period.
Qed.
Lemma may_more u h m n : may u h m -> m<=n -> may u h n.
Proof. intros [f [L T]] A. exists f;split;[intros c b;specialize (L c b);lia|easy]. Qed.
Lemma has_clock u h m p : clock u h m p -> may u h m.
Proof. intros [f [L [T _]]];exists f;easy. Qed.

Definition ternary : Code := fun _ b=>b mod 3.
Lemma shared_works : answers known ternary.
Proof. apply direct;vm_compute;reflexivity. Qed.

Lemma triangle3 a b c m : a<m -> b<m -> c<m -> a<>b -> b<>c -> a<>c -> 3<=m.
Proof. lia. Qed.

Lemma need (u:Info) (f:Code) k i t j :
  answers u f -> In ((k,i),(t,j)) wires -> u k=u t -> f k i<>f t j.
Proof. intros A E. exact (proj1 (necessary _ _ A) _ _ E). Qed.
Theorem width m : shared m <-> 3<=m.
Proof.
  split.
  - intros [g [B A]]. apply (triangle3 (g 9) (g 10) (g 11) m);try apply B.
    + exact (need _ _ 11 9 11 10 A ltac:(unfold wires;cbn [In];intuition) eq_refl).
    + exact (need _ _ 14 10 14 11 A ltac:(unfold wires;cbn [In];intuition) eq_refl).
    + exact (need _ _ 46 9 46 11 A ltac:(unfold wires;cbn [In];intuition) eq_refl).
  - intro H. exists (fun b=>b mod 3). split;[intro b;pose proof (Nat.mod_upper_bound b 3 ltac:(lia));lia|apply shared_works].
Qed.

Definition two (h:Hint) : Tag := fun c b =>
   if Bool.eqb c (h 46) then
     if Bool.eqb c (h 11) then (b+(if b<?11 then 0 else 1)) mod 2
     else ((b+1)/2) mod 2
   else b mod 2.
Lemma two_size h : bounded 2 (two h).
Proof. intros c b. unfold two. destruct (Bool.eqb c (h 46)), (Bool.eqb c (h 11));apply Nat.mod_upper_bound;lia. Qed.

Definition enables (r t u:bool) := u || (r && t).
Definition allB (f:bool->bool) := f false && f true.
Lemma all_ok f : allB f=true -> forall b,f b=true.
Proof. unfold allB;rewrite andb_true_iff;intros H [|];tauto. Qed.
Lemma two_checks r s t u v w : enables r t u=true ->
   verify known (use (layout r s t u v w) (two (layout r s t u v w)))=true.
Proof.
  let check := constr:(fun r s t u v w =>
    negb (enables r t u) || verify known (use (layout r s t u v w) (two (layout r s t u v w)))) in
  assert (C : allB (fun a=> allB (fun b=>allB (fun c=>allB (fun d=>allB (fun e=>allB
    (fun f=>check a b c d e f))))))=true) by (vm_compute;reflexivity).
  apply all_ok with (b:=r) in C. apply all_ok with (b:=s) in C. apply all_ok with (b:=t) in C.
  apply all_ok with (b:=u) in C. apply all_ok with (b:=v) in C. apply all_ok with (b:=w) in C.
  intro E. rewrite E in C. exact C.
Qed.

Lemma useful h : input h -> may known h 2.
Proof.
  intro I. apply pull. exists (two (shape h)). split;[apply two_size|].
  apply direct,two_checks. unfold input in I. unfold whereAt,enables.
  destruct (h 11),(h 14),(h 29),(h 46);intuition.
Qed.
Lemma need_input h : may known h 2 -> input h.
Proof.
  intros [f [B A]].
  pose proof (need _ _ 11 9 11 10 A ltac:(unfold wires;cbn [In];intuition) eq_refl) as U.
  pose proof (need _ _ 46 9 46 11 A ltac:(unfold wires;cbn [In];intuition) eq_refl) as V.
  pose proof (need _ _ 14 10 14 11 A ltac:(unfold wires;cbn [In];intuition) eq_refl) as X.
  pose proof (need _ _ 29 10 29 11 A ltac:(unfold wires;cbn [In];intuition) eq_refl) as Y.
  unfold input,use in *. destruct (Bool.bool_dec (h 11) (h 46)) as [D|D];[|auto].
  rewrite <-D in V.
  right. split;intro H.
  - rewrite <-H in X. pose proof (triangle3 _ _ _ _ (B (h 11) 9) (B (h 11) 10) (B (h 11) 11) U X V);lia.
  - rewrite <-H in Y. pose proof (triangle3 _ _ _ _ (B (h 11) 9) (B (h 11) 10) (B (h 11) 11) U Y V);lia.
Qed.
Theorem one_bit h : may known h 2 <-> input h.
Proof. split;[apply need_input|apply useful]. Qed.
Lemma known_floor h m : may known h m -> 2<=m.
Proof.
  intros [f [B A]].
  pose proof (need _ _ 11 9 11 10 A ltac:(unfold wires;cbn [In];intuition) eq_refl) as U.
  unfold use in U. pose proof (B (h 11) 9). pose proof (B (h 11) 10);lia.
Qed.
Theorem known_exact h m :
  may known h m <-> (2<=m /\ input h) \/ 3<=m.
Proof.
  split.
  - intro A. pose proof (known_floor _ _ A) as L.
    destruct (le_dec 3 m);[auto|]. left. split;[easy|apply need_input;now replace 2 with m by lia].
  - intros [[M I]|M].
    + apply (may_more _ _ 2);[apply useful|];easy.
    + apply width in M as [g [B T]]. exists (fun _=>g). split;[intros c b;apply B|exact T].
Qed.
