From Stdlib Require Import NArith Bool List PeanoNat Lia.
Require Import Layouts ThreeMarks PrivateLabels.
Import ListNotations.
Open Scope N_scope.



(* X1, X2, X4 and X6 stay in every row. X3, X5, X8 and X9 take turns. *)
Definition stem : N := 1+2+8+32.
Definition quartet := [N.lor stem 4;N.lor stem 16;N.lor stem 128;N.lor stem 256].
Definition quintet : list N := [107;110;122;234;362].
Definition family (n:nat) : list N :=
  match n with
  | 1%nat => [405]
  | 2%nat => [151;279]
  | 3%nat => [31;143;271]
  | 4%nat => quartet
  | 5%nat => quintet
  | _ => []
  end.

Definition checked (n:nat) (xs:list N) :=
  unique xs && Nat.eqb (length xs) n && forallb (fun m => (m <? 2048) && five m) xs &&
  Nat.eqb (weight (pool xs)) (n+4) && subset (pool xs) 511 && subset key (pool xs) &&
  forallb (fun ys => negb (subset key (pool ys))) (drops xs).

Theorem window_law : filter (fun w=>subset w 511) winners=[key].
Proof. vm_compute. reflexivity. Qed.

Theorem each_law (n:nat) (l:(1<=n)%nat) (u:(n<=5)%nat) : checked n (family n)=true.
Proof.
  destruct n as [|[|[|[|[|[|n]]]]]];first [lia|vm_compute;reflexivity].
Qed.

Theorem unpack_law (n:nat) (xs:list N) (h:checked n xs=true) :
    NoDup xs /\ length xs=n /\ (forall x,In x xs -> In x designs) /\
    weight (pool xs)=(n+4)%nat /\ subset (pool xs) 511=true /\ subset key (pool xs)=true /\
    (forall ys,In ys (drops xs) -> subset key (pool ys)=false).
Proof.
  unfold checked in h. rewrite !andb_true_iff in h.
  destruct h as [[[[[[nodup len] ok] size] zone] contains] fails].
  apply Nat.eqb_eq in len,size.
  refine (conj (Layouts.unique_law _ nodup) (conj len (conj _ (conj size (conj zone (conj contains _)))))).
  - intros x m. pose proof (proj1 (forallb_forall _ _) ok x m) as f.
    apply andb_true_iff in f. destruct f as [a b]. apply N.ltb_lt in a.
    apply filter_In. exact (conj (proj2 (grid_law x) a) b).
  - intros ys g. exact (proj1 (negb_true_iff _) (proj1 (forallb_forall _ _) fails ys g)).
Qed.

Theorem quartet_law :
    quartet=[47;59;171;299] /\ pool quartet=447 /\ weight (pool quartet)=8%nat /\
    map pool (drops quartet)=[443;431;319;191] /\
    filter (fun w=>subset w (pool quartet)) winners=[key] /\
    N.lor 47 59=63 /\ weight 63=6%nat.
Proof. vm_compute. repeat split;reflexivity. Qed.

Theorem shadows_law :
    map (fun xs=>filter (fun m=>subset (pool xs) m) maximal) (drops quartet) =
      [[507];[495];[383];[255]].
Proof. vm_compute. reflexivity. Qed.

Theorem fifth_law : pool quintet=511 /\ weight 511=9%nat /\
    map pool (drops quintet)=[510;507;495;383;255] /\ weight key=5%nat /\ key=405.
Proof. vm_compute. repeat split;reflexivity. Qed.
