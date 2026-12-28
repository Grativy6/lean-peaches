From Stdlib Require Import Arith ZArith Lia List.
Require Overlap46 ThreeWords Fare46 Tight46 Windows46 CountGate RowScale Slots46.
Open Scope nat_scope.
Definition allI (p:Z->Prop) := forall u,(0<=u)%Z -> p u.
Definition leI (x y:Z) := (x<=y)%Z.
Definition works := Overlap46.works.
Definition either (a b:Prop) := a \/ b.
Definition allN (p:nat->Prop) := forall n,p n.
Definition both (p q:Prop) := p /\ q.
Definition iffP (p q:Prop) := p <-> q.
Definition given (p q:Prop) := p -> q.
Definition deny (p:Prop) := ~p.
Definition leN (a b:nat) := a<=b.
Definition ltN (a b:nat) := a<b.
Definition eqN (a b:nat) := a=b.
Definition addN (a b:nat) := a+b.
Definition subN (a b:nat) := a-b.
Definition times (a b:nat) := a*b.
Definition order := Nat.log2.
Definition low (x b:nat) := x mod 2^b.
Definition zeros (x d:nat) := Nat.divide (2^d) (RowScale.ways x 46).
Definition hit (n:nat) := 46<n /\ exists b:nat,RowScale.ways n 46=2^b.
Definition held := Windows46.held.
Definition live := Windows46.live.
Definition narrow := Tight46.qualifies.
Definition endAt := ThreeWords.top.
Definition route := ThreeWords.route.
Definition sheet := ThreeWords.sheet.
Definition samples := Windows46.samples.
Definition pair := Tight46.pair.
Definition universal c := Fare46.universal (Z.of_nat c).
Definition pinch c := Fare46.pinch (Z.of_nat c).
Definition separated := Slots46.separate.
Definition limited := Windows46.familyBound.
Definition complete := Windows46.account.
Local Opaque Windows46.held Windows46.live Tight46.qualifies RowScale.ways
  ThreeWords.sheet Windows46.samples Tight46.pair.

Definition WarningLaw : Prop :=
  allN (fun n => iffP (held n) (hit n))
.

Definition KnownLaw : Prop :=
  held 93
.

Definition ScheduleLaw : Prop :=
  route 16 377
.

Definition LeastLaw : Prop :=
  allN (fun a => allN (fun b => given (route a b) (both (leN 16 a) (leN 377 b))))
.

Definition TwoLaw : Prop :=
  allN (fun a => given (leN (addN a 3) 92) (ltN (times 46 (subN a 7)) (addN endAt 3)))
.

Definition EarlyLaw : Prop :=
  given sheet (allN (fun x => given (held x) (given (ltN (order x) endAt) (eqN x 93))))
.

Definition CloseLaw : Prop :=
  allN (fun d => allN (fun x => allN (fun y => given (leN 16 d)
    (given (zeros x d) (given (zeros y d) (given (eqN (low x 9) (low y 9))
      (eqN (low x (subN d 3)) (low y (subN d 3)))))))))
.

Definition SharpLaw : Prop :=
  allN (fun d => given (leN 16 d) (pair d))
.

Definition PriceLaw : Prop :=
  allN (fun c => iffP (universal c) (leN 3805 c))
.

Definition LimitLaw : Prop :=
  pinch 3804
.

Definition CatchLaw : Prop :=
  allN (fun x => given (held x) (given (leN endAt (order x)) (narrow x)))
.

Definition RegisterLaw : Prop :=
  given sheet (allN (fun x => given (held x) (live x)))
.

Definition UniqueLaw : Prop :=
  given samples (allN (fun x => allN (fun y => given (narrow x) (given (narrow y)
    (given (eqN (low x 9) (low y 9)) (eqN x y))))))
.

Definition SeparateLaw : Prop :=
  given sheet (given samples separated)
.

Definition ReserveLaw : Prop :=
  given samples (limited live 45)
.

Definition CapLaw : Prop :=
  given sheet (given samples (limited held 45))
.

Definition DiscountLaw : Prop :=
  given sheet (given samples (allN (fun x => given (narrow x)
    (given (deny (held x)) (limited held 44)))))
.

Definition WholeLaw : Prop :=
  given sheet (given samples (both (held 93) (complete held 45)))
.

Definition GapLaw : Prop :=
  allI (fun v => given (leI 645993 v) (iffP (works v) (either (leI v 675061) (leI 676788 v))))
.

Theorem warning_law : WarningLaw.
Proof.
  intro n. exact (CountGate.power_rule n 46).
Qed.

Theorem known_law : KnownLaw.
Proof.
  exact Windows46.known.
Qed.

Theorem schedule_law : ScheduleLaw.
Proof.
  exact ThreeWords.short.
Qed.

Theorem least_law : LeastLaw.
Proof.
  exact ThreeWords.least.
Qed.

Theorem two_law : TwoLaw.
Proof.
  exact ThreeWords.two.
Qed.

Theorem early_law : EarlyLaw.
Proof.
  intros s x h l. apply (ThreeWords.earlier s x);[apply CountGate.power_rule;exact h|exact l].
Qed.

Theorem close_law : CloseLaw.
Proof.
  intros d x y. exact (Tight46.core x y d).
Qed.

Theorem sharp_law : SharpLaw.
Proof.
  exact Tight46.sharp.
Qed.

Theorem price_law : PriceLaw.
Proof.
  intro c. unfold universal,iffP,leN. rewrite Fare46.price,Nat2Z.inj_le. reflexivity.
Qed.

Theorem limit_law : LimitLaw.
Proof.
  exact (Fare46.lower _ (Z.le_refl _)).
Qed.

Theorem catch_law : CatchLaw.
Proof.
  intros x h l. apply Tight46.catches;[apply CountGate.power_rule;exact h|exact l].
Qed.

Theorem register_law : RegisterLaw.
Proof.
  exact Windows46.register.
Qed.

Theorem unique_law : UniqueLaw.
Proof.
  exact Windows46.one.
Qed.

Theorem separate_law : SeparateLaw.
Proof.
  exact Windows46.sep.
Qed.

Theorem reserve_law : ReserveLaw.
Proof.
  exact Windows46.reserve.
Qed.

Theorem cap_law : CapLaw.
Proof.
  exact Windows46.hit_limit.
Qed.

Theorem discount_law : DiscountLaw.
Proof.
  exact Windows46.fewer.
Qed.

Theorem whole_law : WholeLaw.
Proof.
  exact Windows46.census.
Qed.

Theorem gap_law : GapLaw.
Proof.
  intros v _. exact (Overlap46.gap v).
Qed.
