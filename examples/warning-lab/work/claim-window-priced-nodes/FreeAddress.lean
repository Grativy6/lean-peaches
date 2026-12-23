import WhatMustTravel
import Inverse
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {k a w b y x i m n : ℕ}

theorem Meter.count_bits (H : Meter k a w s) (hi : i∈s)
    (X : x≡i [MOD 2^radius s i]) (Y : y≡i [MOD 2^radius s i])
    (e : rent s i+m=b+w) :
    ways x k ≡ ways y k [MOD 2^b] ↔ x≡y [MOD 2^m] := by
  have r := H.normal.precision hi X Y m
  rwa [e,reports_at,reports_at,Nat.cast_mul,Nat.cast_mul,←mul_sub,
    factorial_cancel H.factorial,cast_same] at r

theorem lower (H : Meter k a w s) : 2^k.log2≤k :=
  Nat.log2_self_le H.positive.ne'

theorem upper (H : Meter k a w s) : k<2*2^k.log2 := by
  rw [←Nat.pow_succ']
  exact (Nat.log2_lt H.positive.ne').mp (Nat.lt_succ_self _)

theorem free_radius (H : Meter k a w s) (hi : i∈s) (free : request s w i=0) :
    radius s i=k.log2 := by
  have eq := H.exact hi
  have floor := H.floor i hi
  have index := H.spacing
  have max := lower H
  by_contra ne
  have lt : radius s i<k.log2 := by omega
  have cap := (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.succ_le_of_lt lt)).trans max
  rw [Nat.pow_succ] at cap
  let x := i%2^radius s i
  have small : x<2^radius s i := Nat.mod_lt _ (Nat.two_pow_pos _)
  have X : x≡i [MOD 2^radius s i] := Nat.mod_mod _ _
  by_cases z : x=0
  · have same : 0≡2^k.log2 [MOD 2^(radius s i+1)] :=
      (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow _ lt)).symm
    have same' := same.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_succ _))
    rw [z] at X
    have h := (H.count_bits (b:=1) hi X (same'.symm.trans X)
      (show rent s i+(radius s i+1)=1+w by omega)).mpr same
    rw [saturated _ _ (Nat.zero_le _),saturated _ _ max] at h
    have dv : 2∣2^((2:ℕ)^k.log2) := Nat.pow_dvd_pow _ (Nat.two_pow_pos _ : 1≤(2:ℕ)^k.log2)
    exact (by decide : ¬(1≡0 [MOD 2])) (h.trans (Nat.modEq_zero_iff_dvd.mpr dv))
  · have u := first_new x (radius s i)
    have h := H.count_bits hi X (u.1.symm.trans X)
      (show rent s i+(radius s i+1)=1+w by omega)
    rw [saturated _ _ (by omega : x≤k),saturated _ _ (by omega : x+2^radius s i≤k)] at h
    exact u.2 (h.mp ((Nat.modEq_zero_iff_dvd.mpr
      (Nat.pow_dvd_pow _ (by omega : 1≤x))).trans (Nat.modEq_zero_iff_dvd.mpr
        (Nat.pow_dvd_pow _ (by omega : 1≤x+2^radius s i))).symm))

def responsive (k i : ℕ) := Lift.response (2^k.log2) i k%2=1
instance (k i : ℕ) : Decidable (responsive k i) := by unfold responsive;infer_instance

theorem free_active (H : Meter k a w s) (hi : i∈s) (free : request s w i=0) :
    responsive k (i%2^k.log2) := by
  let x := i%2^k.log2
  have e := free_radius H hi free
  have X : x≡i [MOD 2^k.log2] := Nat.mod_mod _ _
  have a := first_new x k.log2
  have test := H.exact hi
  have p := H.count_bits hi (by rw [e];exact X : x≡i [MOD 2^radius s i])
    (by rw [e];exact a.1.symm.trans X : x+2^k.log2≡i [MOD 2^radius s i])
    (show rent s i+(k.log2+1)=1+w by omega)
  have pulse := Lift.pulse x k k.log2 0 (upper H)
  rcases Nat.mod_two_eq_zero_or_one (Lift.response (2^k.log2) x k) with ev|od
  · apply False.elim
    apply a.2
    apply p.mp
    rw [Nat.pow_zero,one_mul,add_zero,←Nat.add_mod_mod,ev,add_zero] at pulse
    exact pulse.symm
  exact od

end Window.Addresses
