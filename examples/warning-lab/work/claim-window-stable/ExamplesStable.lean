import Price

/- The third argument of first after the two inequalities is a finite
   stable-branch calculation. Each theorem quantifies over all later
   precisions and all readings that refine its zero prefix. -/
namespace Window.Census
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem settled1 : Settled 1 1 1 :=
  first (B:=1) (by decide) (by decide) (by decide +kernel) (.inl rfl)

theorem settled2 : Settled 2 1 2 :=
  first (B:=1) (by decide) (by decide) (by decide +kernel) (.inl rfl)

theorem settled3 : Settled 3 6 17 :=
  first (B:=6) (by decide) (by decide) (by decide +kernel) (.inr (by decide +kernel))

theorem settled4 : Settled 4 1 4 :=
  first (B:=1) (by decide) (by decide) (by decide +kernel) (.inl rfl)

theorem settled5 : Settled 5 3 12 :=
  first (B:=4) (by decide) (by decide) (by decide +kernel) (.inr (by decide +kernel))

theorem settled6 : Settled 6 4 14 :=
  first (B:=4) (by decide) (by decide) (by decide +kernel) (.inr (by decide +kernel))

theorem settled7 : Settled 7 9 167 :=
  first (B:=12) (by decide) (by decide) (by decide +kernel) (.inr (by decide +kernel))

theorem settled8 : Settled 8 1 8 :=
  first (B:=1) (by decide) (by decide) (by decide +kernel) (.inl rfl)

theorem settled9 : Settled 9 4 28 :=
  first (B:=6) (by decide) (by decide) (by decide +kernel) (.inr (by decide +kernel))

theorem settled10 : Settled 10 5 40 :=
  first (B:=6) (by decide) (by decide) (by decide +kernel) (.inr (by decide +kernel))

theorem settled11 : Settled 11 16 2160 :=
  first (B:=20) (by decide) (by decide) (by decide +kernel) (.inr (by decide +kernel))

theorem settled12 : Settled 12 4 24 :=
  first (B:=4) (by decide) (by decide) (by decide +kernel) (.inr (by decide +kernel))

theorem settled13 : Settled 13 6 68 :=
  first (B:=8) (by decide) (by decide) (by decide +kernel) (.inr (by decide +kernel))

theorem settled14 : Settled 14 12 60 :=
  first (B:=12) (by decide) (by decide) (by decide +kernel) (.inr (by decide +kernel))

theorem settled15 : Settled 15 12 1391 :=
  first (B:=18) (by decide) (by decide) (by decide +kernel) (.inr (by decide +kernel))

theorem settled16 : Settled 16 1 16 :=
  first (B:=1) (by decide) (by decide) (by decide +kernel) (.inl rfl)

theorem settled17 : Settled 17 5 64 :=
  first (B:=8) (by decide) (by decide) (by decide +kernel) (.inr (by decide +kernel))

theorem settled18 : Settled 18 10 168 :=
  first (B:=12) (by decide) (by decide) (by decide +kernel) (.inr (by decide +kernel))

end Window.Census
