From Stdlib Require Import NArith List Bool Lia PeanoNat Sorting.Permutation.
Require Import Candidates Inspect SmallMessages LocalTalk.
Import ListNotations.
Open Scope N_scope.


(* A guess may leave unused slots at the end of the fixed word. *)
Fixpoint Follows (js:list Seat) (p:Plan) {struct p} : Prop :=
  match p with
  | guess _=>True
  | ask s _ l r=>match js with []=>False | j::rest=>s=j /\ Follows rest l /\ Follows rest r end
  end.
Definition probe (p:Plan) (x:N) := match p with guess _=>false | ask _ f _ _=>f x end.
Definition branch (p:Plan) (b:bool) :=
 match p with guess t=>guess t | ask _ _ y n=>if b then y else n end.
Definition step (p:Plan) (x:N) := branch p (probe p x).
Definition output (p:Plan) := match p with guess t=>t | ask _ _ _ _=>(0,0) end.

Theorem pad_law (p:Plan) (js ks:list Seat) (h:Follows js p) :
  Follows (js++ks) p.
Proof.
  revert js h. induction p as [t|s f a ia b ib];intros js h.
  - destruct (js++ks)%list;exact I.
  - destruct js as [|j rest]. contradiction.
    destruct h as [e [l r]]. exact (conj e (conj (ia _ l) (ib _ r))).
Qed.
Theorem step_law (p:Plan) (j:Seat) (js:list Seat) (xs:list N)
    (ok:Follows (j::js) p) :
    Follows js (step p (atSeat j xs)) /\ run xs (step p (atSeat j xs))=run xs p.
Proof.
  destruct p as [t|s f l r].
  - destruct js;split;[exact I|reflexivity|exact I|reflexivity].
  - destruct ok as [e [a b]]. subst s. unfold step,branch,probe.
    cbn [run]. destruct (f (atSeat j xs));auto.
Qed.
Definition play (p:Plan) (a b c d:N) :=
   output (step (step (step (step p a) b) c) d).
Theorem play_law (p:Plan) (s t v w:Seat) (xs:list N) (ok:Follows [s;t;v;w] p) :
    play p (atSeat s xs) (atSeat t xs) (atSeat v xs) (atSeat w xs)=run xs p.
Proof.
  destruct (step_law _ _ _ xs ok) as [i a].
  destruct (step_law _ _ _ xs i) as [j b].
  destruct (step_law _ _ _ xs j) as [k c].
  destruct (step_law _ _ _ xs k) as [h d].
  unfold play. rewrite <-a,<-b,<-c,<-d.
  assert (done:forall q,Follows [] q -> output q=run xs q).
  { intros [|] z. reflexivity. contradiction. }
  now apply done.
Qed.

Definition inside (m u:N) := N.eqb (N.land m u) m.
Fixpoint cover (ms es:list N) (x y:N) {struct es} : bool :=
  if existsb (fun m=> inside m x || inside m y) ms then true else
  match es with
  | []=>false
  | e::rest=>cover ms rest (N.lor x (2^e)) y && cover ms rest x (N.lor y (2^e))
  end.
Definition Mono (f:N->bool) (m:N) (b:bool) :=
   forall e,N.testbit m e=true -> f e=b.
Theorem down_law {f:N->bool} {u m:N} {b:bool} (h:Mono f u b)
    (g:inside m u=true) : Mono f m b.
Proof.
  intros i e. apply h. apply N.eqb_eq in g.
  pose proof (f_equal (fun n=>N.testbit n i) g) as a.
  cbv beta in a. rewrite N.land_spec,e in a. exact a.
Qed.
Theorem up_law {f:N->bool} {u e:N} {b:bool} (h:Mono f u b)
    (g:f e=b) : Mono f (N.lor u (2^e)) b.
Proof.
  intros i m. rewrite N.lor_spec,N.pow2_bits_eqb in m.
  apply orb_true_iff in m. destruct m as [z|z].
  - apply h,z.
  - apply N.eqb_eq in z. subst i. exact g.
Qed.
Theorem cover_law (ms es:list N) (f:N->bool)
    (ok:cover ms es 0 0=true) : exists m,In m ms /\ exists b,Mono f m b.
Proof.
  assert (aux:forall l x y,Mono f x false -> Mono f y true ->
     cover ms l x y=true -> exists m,In m ms /\ exists v,Mono f m v).
  { induction l as [|e l ih];intros x y a b p;cbn [cover] in p;
    destruct (existsb (fun m=>inside m x || inside m y) ms) eqn:q;try discriminate.
    all:try (apply existsb_exists in q;destruct q as [m [i t]];exists m;split;
        [exact i|apply orb_true_iff in t;destruct t as [z|z];
          [exists false;exact (down_law a z)|exists true;exact (down_law b z)]]).
    apply andb_true_iff in p. destruct (f e) eqn:t.
    - exact (ih _ _ a (up_law b t) (proj2 p)).
    - exact (ih _ _ (up_law a t) b (proj1 p)). }
  apply (aux es 0 0);try assumption;intros i h;rewrite N.bits_0 in h;discriminate.
Qed.
