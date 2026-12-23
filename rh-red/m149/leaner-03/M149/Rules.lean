import M149.Core
namespace M149
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
theorem tR0_0 {l r : Tape} {z : C} (h : L 1 l (P true r) ⟶* z) : R 0 l (P false r) ⟶* z :=
  To.trans (y := L 1 l (P true r)) (one rfl) h

theorem tL1_0 {l r : Tape} {z : C} (h : L 2 l (P false r) ⟶* z) : L 1 (P false l) r ⟶* z :=
  To.trans (y := L 2 l (P false r)) (one rfl) h

theorem tL2_0 {l r : Tape} {z : C} (h : L 3 l (P true r) ⟶* z) : L 2 (P false l) r ⟶* z :=
  To.trans (y := L 3 l (P true r)) (one rfl) h

theorem tL3_0 {l r : Tape} {z : C} (h : L 4 l (P false r) ⟶* z) : L 3 (P false l) r ⟶* z :=
  To.trans (y := L 4 l (P false r)) (one rfl) h

theorem tL4_0 {l r : Tape} {z : C} (h : L 5 l (P true r) ⟶* z) : L 4 (P false l) r ⟶* z :=
  To.trans (y := L 5 l (P true r)) (one rfl) h

theorem tL5_0 {l r : Tape} {z : C} (h : L 6 l (P true r) ⟶* z) : L 5 (P false l) r ⟶* z :=
  To.trans (y := L 6 l (P true r)) (one rfl) h

theorem tL6_0 {l r : Tape} {z : C} (h : L 7 l (P false r) ⟶* z) : L 6 (P false l) r ⟶* z :=
  To.trans (y := L 7 l (P false r)) (one rfl) h

theorem tL7_0 {l r : Tape} {z : C} (h : L 8 l (P true r) ⟶* z) : L 7 (P false l) r ⟶* z :=
  To.trans (y := L 8 l (P true r)) (one rfl) h

theorem tL8_0 {l r : Tape} {z : C} (h : L 9 l (P false r) ⟶* z) : L 8 (P false l) r ⟶* z :=
  To.trans (y := L 9 l (P false r)) (one rfl) h

theorem tL9_0 {l r : Tape} {z : C} (h : L 10 l (P true r) ⟶* z) : L 9 (P false l) r ⟶* z :=
  To.trans (y := L 10 l (P true r)) (one rfl) h

theorem tL10_0 {l r : Tape} {z : C} (h : L 11 l (P false r) ⟶* z) : L 10 (P false l) r ⟶* z :=
  To.trans (y := L 11 l (P false r)) (one rfl) h

theorem tL11_0 {l r : Tape} {z : C} (h : L 12 l (P true r) ⟶* z) : L 11 (P false l) r ⟶* z :=
  To.trans (y := L 12 l (P true r)) (one rfl) h

theorem tL12_0 {l r : Tape} {z : C} (h : L 13 l (P false r) ⟶* z) : L 12 (P false l) r ⟶* z :=
  To.trans (y := L 13 l (P false r)) (one rfl) h

theorem tL13_0 {l r : Tape} {z : C} (h : L 14 l (P true r) ⟶* z) : L 13 (P false l) r ⟶* z :=
  To.trans (y := L 14 l (P true r)) (one rfl) h

theorem tL14_0 {l r : Tape} {z : C} (h : L 15 l (P true r) ⟶* z) : L 14 (P false l) r ⟶* z :=
  To.trans (y := L 15 l (P true r)) (one rfl) h

theorem tL15_0 {l r : Tape} {z : C} (h : L 16 l (P false r) ⟶* z) : L 15 (P false l) r ⟶* z :=
  To.trans (y := L 16 l (P false r)) (one rfl) h

theorem tL16_0 {l r : Tape} {z : C} (h : L 17 l (P true r) ⟶* z) : L 16 (P false l) r ⟶* z :=
  To.trans (y := L 17 l (P true r)) (one rfl) h

theorem tL17_0 {l r : Tape} {z : C} (h : L 18 l (P true r) ⟶* z) : L 17 (P false l) r ⟶* z :=
  To.trans (y := L 18 l (P true r)) (one rfl) h

theorem tL18_0 {l r : Tape} {z : C} (h : L 19 l (P true r) ⟶* z) : L 18 (P false l) r ⟶* z :=
  To.trans (y := L 19 l (P true r)) (one rfl) h

theorem tL19_0 {l r : Tape} {z : C} (h : L 20 l (P true r) ⟶* z) : L 19 (P false l) r ⟶* z :=
  To.trans (y := L 20 l (P true r)) (one rfl) h

theorem tL20_0 {l r : Tape} {z : C} (h : L 21 l (P true r) ⟶* z) : L 20 (P false l) r ⟶* z :=
  To.trans (y := L 21 l (P true r)) (one rfl) h

theorem tL21_0 {l r : Tape} {z : C} (h : R 27 (P false l) r ⟶* z) : L 21 (P false l) r ⟶* z :=
  To.trans (y := R 27 (P false l) r) (one rfl) h

theorem tR27_1 {l r : Tape} {z : C} (h : R 27 (P true l) r ⟶* z) : R 27 l (P true r) ⟶* z :=
  To.trans (y := R 27 (P true l) r) (one rfl) h

theorem tR27_0 {l r : Tape} {z : C} (h : R 26 (P false l) r ⟶* z) : R 27 l (P false r) ⟶* z :=
  To.trans (y := R 26 (P false l) r) (one rfl) h

theorem tR26_1 {l r : Tape} {z : C} (h : R 26 (P true l) r ⟶* z) : R 26 l (P true r) ⟶* z :=
  To.trans (y := R 26 (P true l) r) (one rfl) h

theorem tR26_0 {l r : Tape} {z : C} (h : R 25 (P false l) r ⟶* z) : R 26 l (P false r) ⟶* z :=
  To.trans (y := R 25 (P false l) r) (one rfl) h

theorem tR25_1 {l r : Tape} {z : C} (h : R 25 (P true l) r ⟶* z) : R 25 l (P true r) ⟶* z :=
  To.trans (y := R 25 (P true l) r) (one rfl) h

theorem tR25_0 {l r : Tape} {z : C} (h : R 24 (P false l) r ⟶* z) : R 25 l (P false r) ⟶* z :=
  To.trans (y := R 24 (P false l) r) (one rfl) h

theorem tR24_1 {l r : Tape} {z : C} (h : R 24 (P true l) r ⟶* z) : R 24 l (P true r) ⟶* z :=
  To.trans (y := R 24 (P true l) r) (one rfl) h

theorem tR24_0 {l r : Tape} {z : C} (h : R 23 (P false l) r ⟶* z) : R 24 l (P false r) ⟶* z :=
  To.trans (y := R 23 (P false l) r) (one rfl) h

theorem tR23_1 {l r : Tape} {z : C} (h : R 23 (P true l) r ⟶* z) : R 23 l (P true r) ⟶* z :=
  To.trans (y := R 23 (P true l) r) (one rfl) h

theorem tR23_0 {l r : Tape} {z : C} (h : R 22 (P false l) r ⟶* z) : R 23 l (P false r) ⟶* z :=
  To.trans (y := R 22 (P false l) r) (one rfl) h

theorem tR22_1 {l r : Tape} {z : C} (h : R 28 (P true l) r ⟶* z) : R 22 l (P true r) ⟶* z :=
  To.trans (y := R 28 (P true l) r) (one rfl) h

theorem tR28_1 {l r : Tape} {z : C} (h : R 35 (P true l) r ⟶* z) : R 28 l (P true r) ⟶* z :=
  To.trans (y := R 35 (P true l) r) (one rfl) h

theorem sR35_1 {l r : Tape} {n : Nat} {z : C} (h : R 35 (S true n l) r ⟶* z) : R 35 l (S true n r) ⟶* z :=
  To.trans (y := R 35 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR35_0 {l r : Tape} {z : C} (h : L 34 l (P false r) ⟶* z) : R 35 l (P false r) ⟶* z :=
  To.trans (y := L 34 l (P false r)) (one rfl) h

theorem tL34_1 {l r : Tape} {z : C} (h : R 34 (P false l) r ⟶* z) : L 34 (P true l) r ⟶* z :=
  To.trans (y := R 34 (P false l) r) (one rfl) h

theorem tR34_0 {l r : Tape} {z : C} (h : L 33 l (P true r) ⟶* z) : R 34 l (P false r) ⟶* z :=
  To.trans (y := L 33 l (P true r)) (one rfl) h

theorem tL33_0 {l r : Tape} {z : C} (h : L 32 l (P false r) ⟶* z) : L 33 (P false l) r ⟶* z :=
  To.trans (y := L 32 l (P false r)) (one rfl) h

theorem sL32_1 {l r : Tape} {n : Nat} {z : C} (h : L 32 l (S true n r) ⟶* z) : L 32 (S true n l) r ⟶* z :=
  To.trans (y := L 32 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL32_1 {l r : Tape} {z : C} (h : L 32 l (P true r) ⟶* z) : L 32 (P true l) r ⟶* z :=
  To.trans (y := L 32 l (P true r)) (one rfl) h

theorem tL32_0 {l r : Tape} {z : C} (h : R 0 (P false l) r ⟶* z) : L 32 (P false l) r ⟶* z :=
  To.trans (y := R 0 (P false l) r) (one rfl) h

theorem tR28_0 {l r : Tape} {z : C} (h : R 17 (P true l) r ⟶* z) : R 28 l (P false r) ⟶* z :=
  To.trans (y := R 17 (P true l) r) (one rfl) h

theorem tR17_1 {l r : Tape} {z : C} (h : R 17 (P true l) r ⟶* z) : R 17 l (P true r) ⟶* z :=
  To.trans (y := R 17 (P true l) r) (one rfl) h

theorem sR17_1 {l r : Tape} {n : Nat} {z : C} (h : R 17 (S true n l) r ⟶* z) : R 17 l (S true n r) ⟶* z :=
  To.trans (y := R 17 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR17_0 {l r : Tape} {z : C} (h : L 18 l (P true r) ⟶* z) : R 17 l (P false r) ⟶* z :=
  To.trans (y := L 18 l (P true r)) (one rfl) h

theorem tL18_1 {l r : Tape} {z : C} (h : R 31 (P false l) r ⟶* z) : L 18 (P true l) r ⟶* z :=
  To.trans (y := R 31 (P false l) r) (one rfl) h

theorem tR31_1 {l r : Tape} {z : C} (h : R 31 (P true l) r ⟶* z) : R 31 l (P true r) ⟶* z :=
  To.trans (y := R 31 (P true l) r) (one rfl) h

theorem tR31_0 {l r : Tape} {z : C} (h : R 29 (P false l) r ⟶* z) : R 31 l (P false r) ⟶* z :=
  To.trans (y := R 29 (P false l) r) (one rfl) h

theorem tR29_0 {l r : Tape} {z : C} (h : L 30 l (P true r) ⟶* z) : R 29 l (P false r) ⟶* z :=
  To.trans (y := L 30 l (P true r)) (one rfl) h

theorem tL30_0 {l r : Tape} {z : C} (h : L 33 l (P false r) ⟶* z) : L 30 (P false l) r ⟶* z :=
  To.trans (y := L 33 l (P false r)) (one rfl) h

theorem tL33_1 {l r : Tape} {z : C} (h : L 33 l (P true r) ⟶* z) : L 33 (P true l) r ⟶* z :=
  To.trans (y := L 33 l (P true r)) (one rfl) h

theorem tR0_1 {l r : Tape} {z : C} (h : R 36 (P true l) r ⟶* z) : R 0 l (P true r) ⟶* z :=
  To.trans (y := R 36 (P true l) r) (one rfl) h

theorem tR36_0 {l r : Tape} {z : C} (h : L 37 l (P false r) ⟶* z) : R 36 l (P false r) ⟶* z :=
  To.trans (y := L 37 l (P false r)) (one rfl) h

theorem tL37_1 {l r : Tape} {z : C} (h : L 37 l (P true r) ⟶* z) : L 37 (P true l) r ⟶* z :=
  To.trans (y := L 37 l (P true r)) (one rfl) h

theorem tL37_0 {l r : Tape} {z : C} (h : L 38 l (P false r) ⟶* z) : L 37 (P false l) r ⟶* z :=
  To.trans (y := L 38 l (P false r)) (one rfl) h

theorem tL38_1 {l r : Tape} {z : C} (h : L 37 l (P true r) ⟶* z) : L 38 (P true l) r ⟶* z :=
  To.trans (y := L 37 l (P true r)) (one rfl) h

theorem sL37_1 {l r : Tape} {n : Nat} {z : C} (h : L 37 l (S true n r) ⟶* z) : L 37 (S true n l) r ⟶* z :=
  To.trans (y := L 37 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL38_0 {l r : Tape} {z : C} (h : R 39 (P false l) r ⟶* z) : L 38 (P false l) r ⟶* z :=
  To.trans (y := R 39 (P false l) r) (one rfl) h

theorem tR39_0 {l r : Tape} {z : C} (h : R 40 (P false l) r ⟶* z) : R 39 l (P false r) ⟶* z :=
  To.trans (y := R 40 (P false l) r) (one rfl) h

theorem tR36_1 {l r : Tape} {z : C} (h : L 41 l (P true r) ⟶* z) : R 36 l (P true r) ⟶* z :=
  To.trans (y := L 41 l (P true r)) (one rfl) h

theorem tL41_1 {l r : Tape} {z : C} (h : L 41 l (P false r) ⟶* z) : L 41 (P true l) r ⟶* z :=
  To.trans (y := L 41 l (P false r)) (one rfl) h

theorem tL41_0 {l r : Tape} {z : C} (h : R 42 (P true l) r ⟶* z) : L 41 (P false l) r ⟶* z :=
  To.trans (y := R 42 (P true l) r) (one rfl) h

theorem tR42_0 {l r : Tape} {z : C} (h : R 43 (P false l) r ⟶* z) : R 42 l (P false r) ⟶* z :=
  To.trans (y := R 43 (P false l) r) (one rfl) h

theorem tR43_1 {l r : Tape} {z : C} (h : R 43 (P true l) r ⟶* z) : R 43 l (P true r) ⟶* z :=
  To.trans (y := R 43 (P true l) r) (one rfl) h

theorem sR43_1 {l r : Tape} {n : Nat} {z : C} (h : R 43 (S true n l) r ⟶* z) : R 43 l (S true n r) ⟶* z :=
  To.trans (y := R 43 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR43_0 {l r : Tape} {z : C} (h : R 31 (P false l) r ⟶* z) : R 43 l (P false r) ⟶* z :=
  To.trans (y := R 31 (P false l) r) (one rfl) h

theorem sR31_1 {l r : Tape} {n : Nat} {z : C} (h : R 31 (S true n l) r ⟶* z) : R 31 l (S true n r) ⟶* z :=
  To.trans (y := R 31 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR29_1 {l r : Tape} {z : C} (h : R 29 (P true l) r ⟶* z) : R 29 l (P true r) ⟶* z :=
  To.trans (y := R 29 (P true l) r) (one rfl) h

theorem sR29_1 {l r : Tape} {n : Nat} {z : C} (h : R 29 (S true n l) r ⟶* z) : R 29 l (S true n r) ⟶* z :=
  To.trans (y := R 29 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem sL30_1 {l r : Tape} {n : Nat} {z : C} (h : L 30 l (S true n r) ⟶* z) : L 30 (S true n l) r ⟶* z :=
  To.trans (y := L 30 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL30_1 {l r : Tape} {z : C} (h : L 30 l (P true r) ⟶* z) : L 30 (P true l) r ⟶* z :=
  To.trans (y := L 30 l (P true r)) (one rfl) h

theorem sL33_1 {l r : Tape} {n : Nat} {z : C} (h : L 33 l (S true n r) ⟶* z) : L 33 (S true n l) r ⟶* z :=
  To.trans (y := L 33 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tR40_1 {l r : Tape} {z : C} (h : R 44 (P true l) r ⟶* z) : R 40 l (P true r) ⟶* z :=
  To.trans (y := R 44 (P true l) r) (one rfl) h

theorem tR44_1 {l r : Tape} {z : C} (h : R 46 (P true l) r ⟶* z) : R 44 l (P true r) ⟶* z :=
  To.trans (y := R 46 (P true l) r) (one rfl) h

theorem sR46_1 {l r : Tape} {n : Nat} {z : C} (h : R 46 (S true n l) r ⟶* z) : R 46 l (S true n r) ⟶* z :=
  To.trans (y := R 46 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR46_0 {l r : Tape} {z : C} (h : L 45 l (P false r) ⟶* z) : R 46 l (P false r) ⟶* z :=
  To.trans (y := L 45 l (P false r)) (one rfl) h

theorem tL45_1 {l r : Tape} {z : C} (h : R 45 (P false l) r ⟶* z) : L 45 (P true l) r ⟶* z :=
  To.trans (y := R 45 (P false l) r) (one rfl) h

theorem tR45_0 {l r : Tape} {z : C} (h : R 47 (P true l) r ⟶* z) : R 45 l (P false r) ⟶* z :=
  To.trans (y := R 47 (P true l) r) (one rfl) h

theorem tR47_1 {l r : Tape} {z : C} (h : R 46 (P true l) r ⟶* z) : R 47 l (P true r) ⟶* z :=
  To.trans (y := R 46 (P true l) r) (one rfl) h

theorem tR47_0 {l r : Tape} {z : C} (h : L 48 l (P false r) ⟶* z) : R 47 l (P false r) ⟶* z :=
  To.trans (y := L 48 l (P false r)) (one rfl) h

theorem tL48_1 {l r : Tape} {z : C} (h : L 48 l (P false r) ⟶* z) : L 48 (P true l) r ⟶* z :=
  To.trans (y := L 48 l (P false r)) (one rfl) h

theorem tL48_0 {l r : Tape} {z : C} (h : L 50 l (P false r) ⟶* z) : L 48 (P false l) r ⟶* z :=
  To.trans (y := L 50 l (P false r)) (one rfl) h

theorem sL50_1 {l r : Tape} {n : Nat} {z : C} (h : L 50 l (S true n r) ⟶* z) : L 50 (S true n l) r ⟶* z :=
  To.trans (y := L 50 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL50_1 {l r : Tape} {z : C} (h : L 50 l (P true r) ⟶* z) : L 50 (P true l) r ⟶* z :=
  To.trans (y := L 50 l (P true r)) (one rfl) h

theorem tL50_0 {l r : Tape} {z : C} (h : L 49 l (P false r) ⟶* z) : L 50 (P false l) r ⟶* z :=
  To.trans (y := L 49 l (P false r)) (one rfl) h

theorem tR44_0 {l r : Tape} {z : C} (h : R 1 (P false l) r ⟶* z) : R 44 l (P false r) ⟶* z :=
  To.trans (y := R 1 (P false l) r) (one rfl) h

theorem tR1_1 {l r : Tape} {z : C} (h : R 1 (P true l) r ⟶* z) : R 1 l (P true r) ⟶* z :=
  To.trans (y := R 1 (P true l) r) (one rfl) h

theorem sR1_1 {l r : Tape} {n : Nat} {z : C} (h : R 1 (S true n l) r ⟶* z) : R 1 l (S true n r) ⟶* z :=
  To.trans (y := R 1 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR1_0 {l r : Tape} {z : C} (h : L 2 l (P false r) ⟶* z) : R 1 l (P false r) ⟶* z :=
  To.trans (y := L 2 l (P false r)) (one rfl) h

theorem tR2_1 {l r : Tape} {z : C} (h : R 51 (P true l) r ⟶* z) : R 2 l (P true r) ⟶* z :=
  To.trans (y := R 51 (P true l) r) (one rfl) h

theorem tR51_0 {l r : Tape} {z : C} (h : L 52 l (P true r) ⟶* z) : R 51 l (P false r) ⟶* z :=
  To.trans (y := L 52 l (P true r)) (one rfl) h

theorem tL52_1 {l r : Tape} {z : C} (h : L 52 l (P true r) ⟶* z) : L 52 (P true l) r ⟶* z :=
  To.trans (y := L 52 l (P true r)) (one rfl) h

theorem sL52_1 {l r : Tape} {n : Nat} {z : C} (h : L 52 l (S true n r) ⟶* z) : L 52 (S true n l) r ⟶* z :=
  To.trans (y := L 52 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL52_0 {l r : Tape} {z : C} (h : R 5 (P true l) r ⟶* z) : L 52 (P false l) r ⟶* z :=
  To.trans (y := R 5 (P true l) r) (one rfl) h

theorem tR5_1 {l r : Tape} {z : C} (h : L 53 l (P false r) ⟶* z) : R 5 l (P true r) ⟶* z :=
  To.trans (y := L 53 l (P false r)) (one rfl) h

theorem tL53_1 {l r : Tape} {z : C} (h : L 53 l (P true r) ⟶* z) : L 53 (P true l) r ⟶* z :=
  To.trans (y := L 53 l (P true r)) (one rfl) h

theorem tL53_0 {l r : Tape} {z : C} (h : L 54 l (P false r) ⟶* z) : L 53 (P false l) r ⟶* z :=
  To.trans (y := L 54 l (P false r)) (one rfl) h

theorem tL54_0 {l r : Tape} {z : C} (h : R 55 (P true l) r ⟶* z) : L 54 (P false l) r ⟶* z :=
  To.trans (y := R 55 (P true l) r) (one rfl) h

theorem tR55_0 {l r : Tape} {z : C} (h : R 59 (P false l) r ⟶* z) : R 55 l (P false r) ⟶* z :=
  To.trans (y := R 59 (P false l) r) (one rfl) h

theorem tR59_1 {l r : Tape} {z : C} (h : R 59 (P true l) r ⟶* z) : R 59 l (P true r) ⟶* z :=
  To.trans (y := R 59 (P true l) r) (one rfl) h

theorem tR59_0 {l r : Tape} {z : C} (h : R 58 (P false l) r ⟶* z) : R 59 l (P false r) ⟶* z :=
  To.trans (y := R 58 (P false l) r) (one rfl) h

theorem sR58_1 {l r : Tape} {n : Nat} {z : C} (h : R 58 (S true n l) r ⟶* z) : R 58 l (S true n r) ⟶* z :=
  To.trans (y := R 58 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR58_1 {l r : Tape} {z : C} (h : R 58 (P true l) r ⟶* z) : R 58 l (P true r) ⟶* z :=
  To.trans (y := R 58 (P true l) r) (one rfl) h

theorem tR58_0 {l r : Tape} {z : C} (h : R 57 (P false l) r ⟶* z) : R 58 l (P false r) ⟶* z :=
  To.trans (y := R 57 (P false l) r) (one rfl) h

theorem tR57_1 {l r : Tape} {z : C} (h : R 57 (P true l) r ⟶* z) : R 57 l (P true r) ⟶* z :=
  To.trans (y := R 57 (P true l) r) (one rfl) h

theorem sR57_1 {l r : Tape} {n : Nat} {z : C} (h : R 57 (S true n l) r ⟶* z) : R 57 l (S true n r) ⟶* z :=
  To.trans (y := R 57 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR57_0 {l r : Tape} {z : C} (h : R 56 (P false l) r ⟶* z) : R 57 l (P false r) ⟶* z :=
  To.trans (y := R 56 (P false l) r) (one rfl) h

theorem tR56_1 {l r : Tape} {z : C} (h : R 56 (P true l) r ⟶* z) : R 56 l (P true r) ⟶* z :=
  To.trans (y := R 56 (P true l) r) (one rfl) h

theorem sR56_1 {l r : Tape} {n : Nat} {z : C} (h : R 56 (S true n l) r ⟶* z) : R 56 l (S true n r) ⟶* z :=
  To.trans (y := R 56 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR56_0 {l r : Tape} {z : C} (h : L 7 l (P false r) ⟶* z) : R 56 l (P false r) ⟶* z :=
  To.trans (y := L 7 l (P false r)) (one rfl) h

theorem tR7_1 {l r : Tape} {z : C} (h : L 60 l (P true r) ⟶* z) : R 7 l (P true r) ⟶* z :=
  To.trans (y := L 60 l (P true r)) (one rfl) h

theorem tL60_0 {l r : Tape} {z : C} (h : R 61 (P false l) r ⟶* z) : L 60 (P false l) r ⟶* z :=
  To.trans (y := R 61 (P false l) r) (one rfl) h

theorem tR61_1 {l r : Tape} {z : C} (h : R 61 (P true l) r ⟶* z) : R 61 l (P true r) ⟶* z :=
  To.trans (y := R 61 (P true l) r) (one rfl) h

theorem tR61_0 {l r : Tape} {z : C} (h : R 62 (P false l) r ⟶* z) : R 61 l (P false r) ⟶* z :=
  To.trans (y := R 62 (P false l) r) (one rfl) h

theorem tR62_1 {l r : Tape} {z : C} (h : R 61 (P true l) r ⟶* z) : R 62 l (P true r) ⟶* z :=
  To.trans (y := R 61 (P true l) r) (one rfl) h

theorem sR61_1 {l r : Tape} {n : Nat} {z : C} (h : R 61 (S true n l) r ⟶* z) : R 61 l (S true n r) ⟶* z :=
  To.trans (y := R 61 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR62_0 {l r : Tape} {z : C} (h : L 63 l (P false r) ⟶* z) : R 62 l (P false r) ⟶* z :=
  To.trans (y := L 63 l (P false r)) (one rfl) h

theorem tL63_0 {l r : Tape} {z : C} (h : L 8 l (P false r) ⟶* z) : L 63 (P false l) r ⟶* z :=
  To.trans (y := L 8 l (P false r)) (one rfl) h

theorem tL60_1 {l r : Tape} {z : C} (h : R 64 (P true l) r ⟶* z) : L 60 (P true l) r ⟶* z :=
  To.trans (y := R 64 (P true l) r) (one rfl) h

theorem tR64_1 {l r : Tape} {z : C} (h : R 64 (P false l) r ⟶* z) : R 64 l (P true r) ⟶* z :=
  To.trans (y := R 64 (P false l) r) (one rfl) h

theorem tR64_0 {l r : Tape} {z : C} (h : R 67 (P true l) r ⟶* z) : R 64 l (P false r) ⟶* z :=
  To.trans (y := R 67 (P true l) r) (one rfl) h

theorem tR67_1 {l r : Tape} {z : C} (h : R 67 (P true l) r ⟶* z) : R 67 l (P true r) ⟶* z :=
  To.trans (y := R 67 (P true l) r) (one rfl) h

theorem sR67_1 {l r : Tape} {n : Nat} {z : C} (h : R 67 (S true n l) r ⟶* z) : R 67 l (S true n r) ⟶* z :=
  To.trans (y := R 67 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR67_0 {l r : Tape} {z : C} (h : R 66 (P false l) r ⟶* z) : R 67 l (P false r) ⟶* z :=
  To.trans (y := R 66 (P false l) r) (one rfl) h

theorem tR66_1 {l r : Tape} {z : C} (h : R 66 (P true l) r ⟶* z) : R 66 l (P true r) ⟶* z :=
  To.trans (y := R 66 (P true l) r) (one rfl) h

theorem sR66_1 {l r : Tape} {n : Nat} {z : C} (h : R 66 (S true n l) r ⟶* z) : R 66 l (S true n r) ⟶* z :=
  To.trans (y := R 66 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR66_0 {l r : Tape} {z : C} (h : R 65 (P false l) r ⟶* z) : R 66 l (P false r) ⟶* z :=
  To.trans (y := R 65 (P false l) r) (one rfl) h

theorem tR65_1 {l r : Tape} {z : C} (h : R 65 (P true l) r ⟶* z) : R 65 l (P true r) ⟶* z :=
  To.trans (y := R 65 (P true l) r) (one rfl) h

theorem sR65_1 {l r : Tape} {n : Nat} {z : C} (h : R 65 (S true n l) r ⟶* z) : R 65 l (S true n r) ⟶* z :=
  To.trans (y := R 65 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR65_0 {l r : Tape} {z : C} (h : L 108 l (P true r) ⟶* z) : R 65 l (P false r) ⟶* z :=
  To.trans (y := L 108 l (P true r)) (one rfl) h

theorem sL108_1 {l r : Tape} {n : Nat} {z : C} (h : L 108 l (S true n r) ⟶* z) : L 108 (S true n l) r ⟶* z :=
  To.trans (y := L 108 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL108_1 {l r : Tape} {z : C} (h : L 108 l (P true r) ⟶* z) : L 108 (P true l) r ⟶* z :=
  To.trans (y := L 108 l (P true r)) (one rfl) h

theorem tL108_0 {l r : Tape} {z : C} (h : L 107 l (P false r) ⟶* z) : L 108 (P false l) r ⟶* z :=
  To.trans (y := L 107 l (P false r)) (one rfl) h

theorem sL107_1 {l r : Tape} {n : Nat} {z : C} (h : L 107 l (S true n r) ⟶* z) : L 107 (S true n l) r ⟶* z :=
  To.trans (y := L 107 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL107_1 {l r : Tape} {z : C} (h : L 107 l (P true r) ⟶* z) : L 107 (P true l) r ⟶* z :=
  To.trans (y := L 107 l (P true r)) (one rfl) h

theorem tL107_0 {l r : Tape} {z : C} (h : L 6 l (P false r) ⟶* z) : L 107 (P false l) r ⟶* z :=
  To.trans (y := L 6 l (P false r)) (one rfl) h

theorem sL6_1 {l r : Tape} {n : Nat} {z : C} (h : L 6 l (S true n r) ⟶* z) : L 6 (S true n l) r ⟶* z :=
  To.trans (y := L 6 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL6_1 {l r : Tape} {z : C} (h : L 6 l (P true r) ⟶* z) : L 6 (P true l) r ⟶* z :=
  To.trans (y := L 6 l (P true r)) (one rfl) h

theorem tR8_1 {l r : Tape} {z : C} (h : L 105 l (P true r) ⟶* z) : R 8 l (P true r) ⟶* z :=
  To.trans (y := L 105 l (P true r)) (one rfl) h

theorem tL105_0 {l r : Tape} {z : C} (h : L 103 l (P false r) ⟶* z) : L 105 (P false l) r ⟶* z :=
  To.trans (y := L 103 l (P false r)) (one rfl) h

theorem sL103_1 {l r : Tape} {n : Nat} {z : C} (h : L 103 l (S true n r) ⟶* z) : L 103 (S true n l) r ⟶* z :=
  To.trans (y := L 103 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL103_1 {l r : Tape} {z : C} (h : L 103 l (P true r) ⟶* z) : L 103 (P true l) r ⟶* z :=
  To.trans (y := L 103 l (P true r)) (one rfl) h

theorem tL103_0 {l r : Tape} {z : C} (h : L 102 l (P false r) ⟶* z) : L 103 (P false l) r ⟶* z :=
  To.trans (y := L 102 l (P false r)) (one rfl) h

theorem sL102_1 {l r : Tape} {n : Nat} {z : C} (h : L 102 l (S true n r) ⟶* z) : L 102 (S true n l) r ⟶* z :=
  To.trans (y := L 102 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL102_1 {l r : Tape} {z : C} (h : L 102 l (P true r) ⟶* z) : L 102 (P true l) r ⟶* z :=
  To.trans (y := L 102 l (P true r)) (one rfl) h

theorem tL102_0 {l r : Tape} {z : C} (h : L 101 l (P false r) ⟶* z) : L 102 (P false l) r ⟶* z :=
  To.trans (y := L 101 l (P false r)) (one rfl) h

theorem sL101_1 {l r : Tape} {n : Nat} {z : C} (h : L 101 l (S true n r) ⟶* z) : L 101 (S true n l) r ⟶* z :=
  To.trans (y := L 101 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL101_1 {l r : Tape} {z : C} (h : L 101 l (P true r) ⟶* z) : L 101 (P true l) r ⟶* z :=
  To.trans (y := L 101 l (P true r)) (one rfl) h

theorem tL101_0 {l r : Tape} {z : C} (h : L 100 l (P false r) ⟶* z) : L 101 (P false l) r ⟶* z :=
  To.trans (y := L 100 l (P false r)) (one rfl) h

theorem sL100_1 {l r : Tape} {n : Nat} {z : C} (h : L 100 l (S true n r) ⟶* z) : L 100 (S true n l) r ⟶* z :=
  To.trans (y := L 100 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL100_1 {l r : Tape} {z : C} (h : L 100 l (P true r) ⟶* z) : L 100 (P true l) r ⟶* z :=
  To.trans (y := L 100 l (P true r)) (one rfl) h

theorem tL100_0 {l r : Tape} {z : C} (h : R 79 (P false l) r ⟶* z) : L 100 (P false l) r ⟶* z :=
  To.trans (y := R 79 (P false l) r) (one rfl) h

theorem tL105_1 {l r : Tape} {z : C} (h : R 83 (P true l) r ⟶* z) : L 105 (P true l) r ⟶* z :=
  To.trans (y := R 83 (P true l) r) (one rfl) h

theorem tR83_1 {l r : Tape} {z : C} (h : L 106 l (P false r) ⟶* z) : R 83 l (P true r) ⟶* z :=
  To.trans (y := L 106 l (P false r)) (one rfl) h

theorem tL106_1 {l r : Tape} {z : C} (h : L 106 l (P true r) ⟶* z) : L 106 (P true l) r ⟶* z :=
  To.trans (y := L 106 l (P true r)) (one rfl) h

theorem sL106_1 {l r : Tape} {n : Nat} {z : C} (h : L 106 l (S true n r) ⟶* z) : L 106 (S true n l) r ⟶* z :=
  To.trans (y := L 106 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL106_0 {l r : Tape} {z : C} (h : L 15 l (P false r) ⟶* z) : L 106 (P false l) r ⟶* z :=
  To.trans (y := L 15 l (P false r)) (one rfl) h

theorem sL15_1 {l r : Tape} {n : Nat} {z : C} (h : L 15 l (S true n r) ⟶* z) : L 15 (S true n l) r ⟶* z :=
  To.trans (y := L 15 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL15_1 {l r : Tape} {z : C} (h : L 15 l (P true r) ⟶* z) : L 15 (P true l) r ⟶* z :=
  To.trans (y := L 15 l (P true r)) (one rfl) h

theorem tR16_1 {l r : Tape} {z : C} (h : L 12 l (P true r) ⟶* z) : R 16 l (P true r) ⟶* z :=
  To.trans (y := L 12 l (P true r)) (one rfl) h

theorem tL12_1 {l r : Tape} {z : C} (h : L 126 l (P true r) ⟶* z) : L 12 (P true l) r ⟶* z :=
  To.trans (y := L 126 l (P true r)) (one rfl) h

theorem sL126_1 {l r : Tape} {n : Nat} {z : C} (h : L 126 l (S true n r) ⟶* z) : L 126 (S true n l) r ⟶* z :=
  To.trans (y := L 126 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL126_0 {l r : Tape} {z : C} (h : R 125 (P false l) r ⟶* z) : L 126 (P false l) r ⟶* z :=
  To.trans (y := R 125 (P false l) r) (one rfl) h

theorem tR125_1 {l r : Tape} {z : C} (h : L 125 l (P false r) ⟶* z) : R 125 l (P true r) ⟶* z :=
  To.trans (y := L 125 l (P false r)) (one rfl) h

theorem tL125_0 {l r : Tape} {z : C} (h : L 128 l (P true r) ⟶* z) : L 125 (P false l) r ⟶* z :=
  To.trans (y := L 128 l (P true r)) (one rfl) h

theorem sL128_1 {l r : Tape} {n : Nat} {z : C} (h : L 128 l (S true n r) ⟶* z) : L 128 (S true n l) r ⟶* z :=
  To.trans (y := L 128 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL128_1 {l r : Tape} {z : C} (h : L 128 l (P true r) ⟶* z) : L 128 (P true l) r ⟶* z :=
  To.trans (y := L 128 l (P true r)) (one rfl) h

theorem tL128_0 {l r : Tape} {z : C} (h : L 127 l (P false r) ⟶* z) : L 128 (P false l) r ⟶* z :=
  To.trans (y := L 127 l (P false r)) (one rfl) h

theorem tR127_1 {l r : Tape} {z : C} (h : R 127 (P true l) r ⟶* z) : R 127 l (P true r) ⟶* z :=
  To.trans (y := R 127 (P true l) r) (one rfl) h

theorem tR127_0 {l r : Tape} {z : C} (h : R 140 (P true l) r ⟶* z) : R 127 l (P false r) ⟶* z :=
  To.trans (y := R 140 (P true l) r) (one rfl) h

theorem tR140_1 {l r : Tape} {z : C} (h : R 127 (P false l) r ⟶* z) : R 140 l (P true r) ⟶* z :=
  To.trans (y := R 127 (P false l) r) (one rfl) h

theorem sR127_1 {l r : Tape} {n : Nat} {z : C} (h : R 127 (S true n l) r ⟶* z) : R 127 l (S true n r) ⟶* z :=
  To.trans (y := R 127 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR140_0 {l r : Tape} {z : C} (h : L 106 l (P false r) ⟶* z) : R 140 l (P false r) ⟶* z :=
  To.trans (y := L 106 l (P false r)) (one rfl) h

theorem tR13_1 {l r : Tape} {z : C} (h : L 109 l (P true r) ⟶* z) : R 13 l (P true r) ⟶* z :=
  To.trans (y := L 109 l (P true r)) (one rfl) h

theorem tL109_0 {l r : Tape} {z : C} (h : R 61 (P false l) r ⟶* z) : L 109 (P false l) r ⟶* z :=
  To.trans (y := R 61 (P false l) r) (one rfl) h

theorem tL109_1 {l r : Tape} {z : C} (h : R 11 (P true l) r ⟶* z) : L 109 (P true l) r ⟶* z :=
  To.trans (y := R 11 (P true l) r) (one rfl) h

theorem tR11_1 {l r : Tape} {z : C} (h : R 11 (P false l) r ⟶* z) : R 11 l (P true r) ⟶* z :=
  To.trans (y := R 11 (P false l) r) (one rfl) h

theorem tR11_0 {l r : Tape} {z : C} (h : L 12 l (P true r) ⟶* z) : R 11 l (P false r) ⟶* z :=
  To.trans (y := L 12 l (P true r)) (one rfl) h

theorem tR79_1 {l r : Tape} {z : C} (h : R 119 (P true l) r ⟶* z) : R 79 l (P true r) ⟶* z :=
  To.trans (y := R 119 (P true l) r) (one rfl) h

theorem tR119_0 {l r : Tape} {z : C} (h : R 124 (P false l) r ⟶* z) : R 119 l (P false r) ⟶* z :=
  To.trans (y := R 124 (P false l) r) (one rfl) h

theorem tR124_1 {l r : Tape} {z : C} (h : R 124 (P true l) r ⟶* z) : R 124 l (P true r) ⟶* z :=
  To.trans (y := R 124 (P true l) r) (one rfl) h

theorem sR124_1 {l r : Tape} {n : Nat} {z : C} (h : R 124 (S true n l) r ⟶* z) : R 124 l (S true n r) ⟶* z :=
  To.trans (y := R 124 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR124_0 {l r : Tape} {z : C} (h : R 123 (P false l) r ⟶* z) : R 124 l (P false r) ⟶* z :=
  To.trans (y := R 123 (P false l) r) (one rfl) h

theorem tR123_1 {l r : Tape} {z : C} (h : R 123 (P true l) r ⟶* z) : R 123 l (P true r) ⟶* z :=
  To.trans (y := R 123 (P true l) r) (one rfl) h

theorem sR123_1 {l r : Tape} {n : Nat} {z : C} (h : R 123 (S true n l) r ⟶* z) : R 123 l (S true n r) ⟶* z :=
  To.trans (y := R 123 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR123_0 {l r : Tape} {z : C} (h : R 122 (P false l) r ⟶* z) : R 123 l (P false r) ⟶* z :=
  To.trans (y := R 122 (P false l) r) (one rfl) h

theorem tR122_1 {l r : Tape} {z : C} (h : R 122 (P true l) r ⟶* z) : R 122 l (P true r) ⟶* z :=
  To.trans (y := R 122 (P true l) r) (one rfl) h

theorem sR122_1 {l r : Tape} {n : Nat} {z : C} (h : R 122 (S true n l) r ⟶* z) : R 122 l (S true n r) ⟶* z :=
  To.trans (y := R 122 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR122_0 {l r : Tape} {z : C} (h : R 120 (P false l) r ⟶* z) : R 122 l (P false r) ⟶* z :=
  To.trans (y := R 120 (P false l) r) (one rfl) h

theorem tR120_1 {l r : Tape} {z : C} (h : R 120 (P true l) r ⟶* z) : R 120 l (P true r) ⟶* z :=
  To.trans (y := R 120 (P true l) r) (one rfl) h

theorem sR120_1 {l r : Tape} {n : Nat} {z : C} (h : R 120 (S true n l) r ⟶* z) : R 120 l (S true n r) ⟶* z :=
  To.trans (y := R 120 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR120_0 {l r : Tape} {z : C} (h : L 121 l (P false r) ⟶* z) : R 120 l (P false r) ⟶* z :=
  To.trans (y := L 121 l (P false r)) (one rfl) h

theorem tR119_1 {l r : Tape} {z : C} (h : R 46 (P true l) r ⟶* z) : R 119 l (P true r) ⟶* z :=
  To.trans (y := R 46 (P true l) r) (one rfl) h

theorem tR77_1 {l r : Tape} {z : C} (h : L 77 l (P true r) ⟶* z) : R 77 l (P true r) ⟶* z :=
  To.trans (y := L 77 l (P true r)) (one rfl) h

theorem sL77_1 {l r : Tape} {n : Nat} {z : C} (h : L 77 l (S true n r) ⟶* z) : L 77 (S true n l) r ⟶* z :=
  To.trans (y := L 77 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL77_1 {l r : Tape} {z : C} (h : L 77 l (P true r) ⟶* z) : L 77 (P true l) r ⟶* z :=
  To.trans (y := L 77 l (P true r)) (one rfl) h

theorem tL77_0 {l r : Tape} {z : C} (h : L 76 l (P false r) ⟶* z) : L 77 (P false l) r ⟶* z :=
  To.trans (y := L 76 l (P false r)) (one rfl) h

theorem sL76_1 {l r : Tape} {n : Nat} {z : C} (h : L 76 l (S true n r) ⟶* z) : L 76 (S true n l) r ⟶* z :=
  To.trans (y := L 76 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL76_1 {l r : Tape} {z : C} (h : L 76 l (P true r) ⟶* z) : L 76 (P true l) r ⟶* z :=
  To.trans (y := L 76 l (P true r)) (one rfl) h

theorem tL76_0 {l r : Tape} {z : C} (h : L 14 l (P false r) ⟶* z) : L 76 (P false l) r ⟶* z :=
  To.trans (y := L 14 l (P false r)) (one rfl) h

theorem tL14_1 {l r : Tape} {z : C} (h : L 70 l (P true r) ⟶* z) : L 14 (P true l) r ⟶* z :=
  To.trans (y := L 70 l (P true r)) (one rfl) h

theorem tL70_0 {l r : Tape} {z : C} (h : L 13 l (P false r) ⟶* z) : L 70 (P false l) r ⟶* z :=
  To.trans (y := L 13 l (P false r)) (one rfl) h

theorem tL70_1 {l r : Tape} {z : C} (h : L 72 l (P true r) ⟶* z) : L 70 (P true l) r ⟶* z :=
  To.trans (y := L 72 l (P true r)) (one rfl) h

theorem sL72_1 {l r : Tape} {n : Nat} {z : C} (h : L 72 l (S true n r) ⟶* z) : L 72 (S true n l) r ⟶* z :=
  To.trans (y := L 72 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL72_0 {l r : Tape} {z : C} (h : L 19 l (P false r) ⟶* z) : L 72 (P false l) r ⟶* z :=
  To.trans (y := L 19 l (P false r)) (one rfl) h

theorem tL19_1 {l r : Tape} {z : C} (h : L 71 l (P true r) ⟶* z) : L 19 (P true l) r ⟶* z :=
  To.trans (y := L 71 l (P true r)) (one rfl) h

theorem tL71_0 {l r : Tape} {z : C} (h : R 26 (P false l) r ⟶* z) : L 71 (P false l) r ⟶* z :=
  To.trans (y := R 26 (P false l) r) (one rfl) h

theorem sR25_1 {l r : Tape} {n : Nat} {z : C} (h : R 25 (S true n l) r ⟶* z) : R 25 l (S true n r) ⟶* z :=
  To.trans (y := R 25 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem sR24_1 {l r : Tape} {n : Nat} {z : C} (h : R 24 (S true n l) r ⟶* z) : R 24 l (S true n r) ⟶* z :=
  To.trans (y := R 24 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tL71_1 {l r : Tape} {z : C} (h : L 73 l (P true r) ⟶* z) : L 71 (P true l) r ⟶* z :=
  To.trans (y := L 73 l (P true r)) (one rfl) h

theorem sL73_1 {l r : Tape} {n : Nat} {z : C} (h : L 73 l (S true n r) ⟶* z) : L 73 (S true n l) r ⟶* z :=
  To.trans (y := L 73 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL73_0 {l r : Tape} {z : C} (h : L 74 l (P false r) ⟶* z) : L 73 (P false l) r ⟶* z :=
  To.trans (y := L 74 l (P false r)) (one rfl) h

theorem tL74_1 {l r : Tape} {z : C} (h : L 73 l (P true r) ⟶* z) : L 74 (P true l) r ⟶* z :=
  To.trans (y := L 73 l (P true r)) (one rfl) h

theorem tL74_0 {l r : Tape} {z : C} (h : R 75 (P false l) r ⟶* z) : L 74 (P false l) r ⟶* z :=
  To.trans (y := R 75 (P false l) r) (one rfl) h

theorem tR75_0 {l r : Tape} {z : C} (h : R 78 (P false l) r ⟶* z) : R 75 l (P false r) ⟶* z :=
  To.trans (y := R 78 (P false l) r) (one rfl) h

theorem sR78_1 {l r : Tape} {n : Nat} {z : C} (h : R 78 (S true n l) r ⟶* z) : R 78 l (S true n r) ⟶* z :=
  To.trans (y := R 78 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR78_1 {l r : Tape} {z : C} (h : R 78 (P true l) r ⟶* z) : R 78 l (P true r) ⟶* z :=
  To.trans (y := R 78 (P true l) r) (one rfl) h

theorem tR78_0 {l r : Tape} {z : C} (h : R 42 (P false l) r ⟶* z) : R 78 l (P false r) ⟶* z :=
  To.trans (y := R 42 (P false l) r) (one rfl) h

theorem tR54_1 {l r : Tape} {z : C} (h : L 113 l (P true r) ⟶* z) : R 54 l (P true r) ⟶* z :=
  To.trans (y := L 113 l (P true r)) (one rfl) h

theorem tL113_1 {l r : Tape} {z : C} (h : R 118 (P true l) r ⟶* z) : L 113 (P true l) r ⟶* z :=
  To.trans (y := R 118 (P true l) r) (one rfl) h

theorem tR118_1 {l r : Tape} {z : C} (h : R 118 (P false l) r ⟶* z) : R 118 l (P true r) ⟶* z :=
  To.trans (y := R 118 (P false l) r) (one rfl) h

theorem tR118_0 {l r : Tape} {z : C} (h : L 116 l (P true r) ⟶* z) : R 118 l (P false r) ⟶* z :=
  To.trans (y := L 116 l (P true r)) (one rfl) h

theorem tL116_0 {l r : Tape} {z : C} (h : L 73 l (P false r) ⟶* z) : L 116 (P false l) r ⟶* z :=
  To.trans (y := L 73 l (P false r)) (one rfl) h

theorem tL73_1 {l r : Tape} {z : C} (h : L 73 l (P true r) ⟶* z) : L 73 (P true l) r ⟶* z :=
  To.trans (y := L 73 l (P true r)) (one rfl) h

theorem tL113_0 {l r : Tape} {z : C} (h : R 116 (P false l) r ⟶* z) : L 113 (P false l) r ⟶* z :=
  To.trans (y := R 116 (P false l) r) (one rfl) h

theorem tR116_1 {l r : Tape} {z : C} (h : R 115 (P true l) r ⟶* z) : R 116 l (P true r) ⟶* z :=
  To.trans (y := R 115 (P true l) r) (one rfl) h

theorem tR115_0 {l r : Tape} {z : C} (h : R 114 (P true l) r ⟶* z) : R 115 l (P false r) ⟶* z :=
  To.trans (y := R 114 (P true l) r) (one rfl) h

theorem tR114_1 {l r : Tape} {z : C} (h : R 114 (P true l) r ⟶* z) : R 114 l (P true r) ⟶* z :=
  To.trans (y := R 114 (P true l) r) (one rfl) h

theorem sR114_1 {l r : Tape} {n : Nat} {z : C} (h : R 114 (S true n l) r ⟶* z) : R 114 l (S true n r) ⟶* z :=
  To.trans (y := R 114 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR114_0 {l r : Tape} {z : C} (h : L 96 l (P false r) ⟶* z) : R 114 l (P false r) ⟶* z :=
  To.trans (y := L 96 l (P false r)) (one rfl) h

theorem tL96_1 {l r : Tape} {z : C} (h : L 115 l (P true r) ⟶* z) : L 96 (P true l) r ⟶* z :=
  To.trans (y := L 115 l (P true r)) (one rfl) h

theorem tL115_1 {l r : Tape} {z : C} (h : R 117 (P false l) r ⟶* z) : L 115 (P true l) r ⟶* z :=
  To.trans (y := R 117 (P false l) r) (one rfl) h

theorem tR117_1 {l r : Tape} {z : C} (h : R 117 (P true l) r ⟶* z) : R 117 l (P true r) ⟶* z :=
  To.trans (y := R 117 (P true l) r) (one rfl) h

theorem tR117_0 {l r : Tape} {z : C} (h : R 63 (P false l) r ⟶* z) : R 117 l (P false r) ⟶* z :=
  To.trans (y := R 63 (P false l) r) (one rfl) h

theorem tR63_1 {l r : Tape} {z : C} (h : R 117 (P true l) r ⟶* z) : R 63 l (P true r) ⟶* z :=
  To.trans (y := R 117 (P true l) r) (one rfl) h

theorem sR117_1 {l r : Tape} {n : Nat} {z : C} (h : R 117 (S true n l) r ⟶* z) : R 117 l (S true n r) ⟶* z :=
  To.trans (y := R 117 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR63_0 {l r : Tape} {z : C} (h : L 8 l (P false r) ⟶* z) : R 63 l (P false r) ⟶* z :=
  To.trans (y := L 8 l (P false r)) (one rfl) h

theorem tL9_1 {l r : Tape} {z : C} (h : L 69 l (P false r) ⟶* z) : L 9 (P true l) r ⟶* z :=
  To.trans (y := L 69 l (P false r)) (one rfl) h

theorem tL69_0 {l r : Tape} {z : C} (h : L 104 l (P false r) ⟶* z) : L 69 (P false l) r ⟶* z :=
  To.trans (y := L 104 l (P false r)) (one rfl) h

theorem sL104_1 {l r : Tape} {n : Nat} {z : C} (h : L 104 l (S true n r) ⟶* z) : L 104 (S true n l) r ⟶* z :=
  To.trans (y := L 104 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL104_1 {l r : Tape} {z : C} (h : L 104 l (P true r) ⟶* z) : L 104 (P true l) r ⟶* z :=
  To.trans (y := L 104 l (P true r)) (one rfl) h

theorem tL104_0 {l r : Tape} {z : C} (h : L 103 l (P false r) ⟶* z) : L 104 (P false l) r ⟶* z :=
  To.trans (y := L 103 l (P false r)) (one rfl) h

theorem tR42_1 {l r : Tape} {z : C} (h : R 110 (P true l) r ⟶* z) : R 42 l (P true r) ⟶* z :=
  To.trans (y := R 110 (P true l) r) (one rfl) h

theorem tR110_0 {l r : Tape} {z : C} (h : R 111 (P false l) r ⟶* z) : R 110 l (P false r) ⟶* z :=
  To.trans (y := R 111 (P false l) r) (one rfl) h

theorem tR111_1 {l r : Tape} {z : C} (h : R 111 (P true l) r ⟶* z) : R 111 l (P true r) ⟶* z :=
  To.trans (y := R 111 (P true l) r) (one rfl) h

theorem sR111_1 {l r : Tape} {n : Nat} {z : C} (h : R 111 (S true n l) r ⟶* z) : R 111 l (S true n r) ⟶* z :=
  To.trans (y := R 111 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR111_0 {l r : Tape} {z : C} (h : R 112 (P false l) r ⟶* z) : R 111 l (P false r) ⟶* z :=
  To.trans (y := R 112 (P false l) r) (one rfl) h

theorem tR112_1 {l r : Tape} {z : C} (h : R 111 (P true l) r ⟶* z) : R 112 l (P true r) ⟶* z :=
  To.trans (y := R 111 (P true l) r) (one rfl) h

theorem tR112_0 {l r : Tape} {z : C} (h : L 3 l (P false r) ⟶* z) : R 112 l (P false r) ⟶* z :=
  To.trans (y := L 3 l (P false r)) (one rfl) h

theorem tR110_1 {l r : Tape} {z : C} (h : R 46 (P true l) r ⟶* z) : R 110 l (P true r) ⟶* z :=
  To.trans (y := R 46 (P true l) r) (one rfl) h

theorem tR4_1 {l r : Tape} {z : C} (h : L 68 l (P true r) ⟶* z) : R 4 l (P true r) ⟶* z :=
  To.trans (y := L 68 l (P true r)) (one rfl) h

theorem tL68_0 {l r : Tape} {z : C} (h : L 99 l (P false r) ⟶* z) : L 68 (P false l) r ⟶* z :=
  To.trans (y := L 99 l (P false r)) (one rfl) h

theorem sL99_1 {l r : Tape} {n : Nat} {z : C} (h : L 99 l (S true n r) ⟶* z) : L 99 (S true n l) r ⟶* z :=
  To.trans (y := L 99 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL99_1 {l r : Tape} {z : C} (h : L 99 l (P true r) ⟶* z) : L 99 (P true l) r ⟶* z :=
  To.trans (y := L 99 l (P true r)) (one rfl) h

theorem tL99_0 {l r : Tape} {z : C} (h : L 98 l (P false r) ⟶* z) : L 99 (P false l) r ⟶* z :=
  To.trans (y := L 98 l (P false r)) (one rfl) h

theorem sL98_1 {l r : Tape} {n : Nat} {z : C} (h : L 98 l (S true n r) ⟶* z) : L 98 (S true n l) r ⟶* z :=
  To.trans (y := L 98 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL98_1 {l r : Tape} {z : C} (h : L 98 l (P true r) ⟶* z) : L 98 (P true l) r ⟶* z :=
  To.trans (y := L 98 l (P true r)) (one rfl) h

theorem tL98_0 {l r : Tape} {z : C} (h : L 97 l (P false r) ⟶* z) : L 98 (P false l) r ⟶* z :=
  To.trans (y := L 97 l (P false r)) (one rfl) h

theorem sL97_1 {l r : Tape} {n : Nat} {z : C} (h : L 97 l (S true n r) ⟶* z) : L 97 (S true n l) r ⟶* z :=
  To.trans (y := L 97 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL97_1 {l r : Tape} {z : C} (h : L 97 l (P true r) ⟶* z) : L 97 (P true l) r ⟶* z :=
  To.trans (y := L 97 l (P true r)) (one rfl) h

theorem tL97_0 {l r : Tape} {z : C} (h : L 53 l (P false r) ⟶* z) : L 97 (P false l) r ⟶* z :=
  To.trans (y := L 53 l (P false r)) (one rfl) h

theorem sL53_1 {l r : Tape} {n : Nat} {z : C} (h : L 53 l (S true n r) ⟶* z) : L 53 (S true n l) r ⟶* z :=
  To.trans (y := L 53 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL68_1 {l r : Tape} {z : C} (h : L 130 l (P true r) ⟶* z) : L 68 (P true l) r ⟶* z :=
  To.trans (y := L 130 l (P true r)) (one rfl) h

theorem sL130_1 {l r : Tape} {n : Nat} {z : C} (h : L 130 l (S true n r) ⟶* z) : L 130 (S true n l) r ⟶* z :=
  To.trans (y := L 130 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL130_0 {l r : Tape} {z : C} (h : R 129 (P false l) r ⟶* z) : L 130 (P false l) r ⟶* z :=
  To.trans (y := R 129 (P false l) r) (one rfl) h

theorem tR129_1 {l r : Tape} {z : C} (h : L 129 l (P false r) ⟶* z) : R 129 l (P true r) ⟶* z :=
  To.trans (y := L 129 l (P false r)) (one rfl) h

theorem tL129_0 {l r : Tape} {z : C} (h : L 131 l (P true r) ⟶* z) : L 129 (P false l) r ⟶* z :=
  To.trans (y := L 131 l (P true r)) (one rfl) h

theorem tL131_1 {l r : Tape} {z : C} (h : L 130 l (P true r) ⟶* z) : L 131 (P true l) r ⟶* z :=
  To.trans (y := L 130 l (P true r)) (one rfl) h

theorem tL131_0 {l r : Tape} {z : C} (h : R 132 (P false l) r ⟶* z) : L 131 (P false l) r ⟶* z :=
  To.trans (y := R 132 (P false l) r) (one rfl) h

theorem tR132_1 {l r : Tape} {z : C} (h : R 132 (P false l) r ⟶* z) : R 132 l (P true r) ⟶* z :=
  To.trans (y := R 132 (P false l) r) (one rfl) h

theorem tR132_0 {l r : Tape} {z : C} (h : R 134 (P false l) r ⟶* z) : R 132 l (P false r) ⟶* z :=
  To.trans (y := R 134 (P false l) r) (one rfl) h

theorem sR134_1 {l r : Tape} {n : Nat} {z : C} (h : R 134 (S true n l) r ⟶* z) : R 134 l (S true n r) ⟶* z :=
  To.trans (y := R 134 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR134_1 {l r : Tape} {z : C} (h : R 134 (P true l) r ⟶* z) : R 134 l (P true r) ⟶* z :=
  To.trans (y := R 134 (P true l) r) (one rfl) h

theorem tR134_0 {l r : Tape} {z : C} (h : R 133 (P false l) r ⟶* z) : R 134 l (P false r) ⟶* z :=
  To.trans (y := R 133 (P false l) r) (one rfl) h

theorem tR133_1 {l r : Tape} {z : C} (h : R 133 (P true l) r ⟶* z) : R 133 l (P true r) ⟶* z :=
  To.trans (y := R 133 (P true l) r) (one rfl) h

theorem sR133_1 {l r : Tape} {n : Nat} {z : C} (h : R 133 (S true n l) r ⟶* z) : R 133 l (S true n r) ⟶* z :=
  To.trans (y := R 133 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR133_0 {l r : Tape} {z : C} (h : R 3 (P true l) r ⟶* z) : R 133 l (P false r) ⟶* z :=
  To.trans (y := R 3 (P true l) r) (one rfl) h

theorem tR3_1 {l r : Tape} {z : C} (h : R 133 (P false l) r ⟶* z) : R 3 l (P true r) ⟶* z :=
  To.trans (y := R 133 (P false l) r) (one rfl) h

theorem tR3_0 {l r : Tape} {z : C} (h : L 4 l (P false r) ⟶* z) : R 3 l (P false r) ⟶* z :=
  To.trans (y := L 4 l (P false r)) (one rfl) h

theorem tR121_1 {l r : Tape} {z : C} (h : L 121 l (P false r) ⟶* z) : R 121 l (P true r) ⟶* z :=
  To.trans (y := L 121 l (P false r)) (one rfl) h

theorem sL121_1 {l r : Tape} {n : Nat} {z : C} (h : L 121 l (S false n r) ⟶* z) : L 121 (S true n l) r ⟶* z :=
  To.trans (y := L 121 l (S false n r)) (pushL (w := false) (fun l r => one rfl) n l r) h

theorem tL121_0 {l r : Tape} {z : C} (h : R 135 (P false l) r ⟶* z) : L 121 (P false l) r ⟶* z :=
  To.trans (y := R 135 (P false l) r) (one rfl) h

theorem tR135_0 {l r : Tape} {z : C} (h : L 136 l (P true r) ⟶* z) : R 135 l (P false r) ⟶* z :=
  To.trans (y := L 136 l (P true r)) (one rfl) h

theorem tL136_0 {l r : Tape} {z : C} (h : L 137 l (P false r) ⟶* z) : L 136 (P false l) r ⟶* z :=
  To.trans (y := L 137 l (P false r)) (one rfl) h

theorem sL137_1 {l r : Tape} {n : Nat} {z : C} (h : L 137 l (S true n r) ⟶* z) : L 137 (S true n l) r ⟶* z :=
  To.trans (y := L 137 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tL137_1 {l r : Tape} {z : C} (h : L 137 l (P true r) ⟶* z) : L 137 (P true l) r ⟶* z :=
  To.trans (y := L 137 l (P true r)) (one rfl) h

theorem tL137_0 {l r : Tape} {z : C} (h : L 39 l (P false r) ⟶* z) : L 137 (P false l) r ⟶* z :=
  To.trans (y := L 39 l (P false r)) (one rfl) h

theorem tL39_1 {l r : Tape} {z : C} (h : L 137 l (P true r) ⟶* z) : L 39 (P true l) r ⟶* z :=
  To.trans (y := L 137 l (P true r)) (one rfl) h

theorem tL39_0 {l r : Tape} {z : C} (h : R 40 (P false l) r ⟶* z) : L 39 (P false l) r ⟶* z :=
  To.trans (y := R 40 (P false l) r) (one rfl) h

theorem tR40_0 {l r : Tape} {z : C} (h : R 139 (P false l) r ⟶* z) : R 40 l (P false r) ⟶* z :=
  To.trans (y := R 139 (P false l) r) (one rfl) h

theorem sR139_1 {l r : Tape} {n : Nat} {z : C} (h : R 139 (S true n l) r ⟶* z) : R 139 l (S true n r) ⟶* z :=
  To.trans (y := R 139 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR139_1 {l r : Tape} {z : C} (h : R 139 (P true l) r ⟶* z) : R 139 l (P true r) ⟶* z :=
  To.trans (y := R 139 (P true l) r) (one rfl) h

theorem tR139_0 {l r : Tape} {z : C} (h : R 138 (P false l) r ⟶* z) : R 139 l (P false r) ⟶* z :=
  To.trans (y := R 138 (P false l) r) (one rfl) h

theorem sR138_1 {l r : Tape} {n : Nat} {z : C} (h : R 138 (S true n l) r ⟶* z) : R 138 l (S true n r) ⟶* z :=
  To.trans (y := R 138 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR138_1 {l r : Tape} {z : C} (h : R 138 (P true l) r ⟶* z) : R 138 l (P true r) ⟶* z :=
  To.trans (y := R 138 (P true l) r) (one rfl) h

theorem tR138_0 {l r : Tape} {z : C} (h : R 135 (P false l) r ⟶* z) : R 138 l (P false r) ⟶* z :=
  To.trans (y := R 135 (P false l) r) (one rfl) h

theorem tR135_1 {l r : Tape} {z : C} (h : R 141 (P true l) r ⟶* z) : R 135 l (P true r) ⟶* z :=
  To.trans (y := R 141 (P true l) r) (one rfl) h

theorem tR141_0 {l r : Tape} {z : C} (h : R 148 (P false l) r ⟶* z) : R 141 l (P false r) ⟶* z :=
  To.trans (y := R 148 (P false l) r) (one rfl) h

theorem tR148_1 {l r : Tape} {z : C} (h : R 148 (P true l) r ⟶* z) : R 148 l (P true r) ⟶* z :=
  To.trans (y := R 148 (P true l) r) (one rfl) h

theorem sR148_1 {l r : Tape} {n : Nat} {z : C} (h : R 148 (S true n l) r ⟶* z) : R 148 l (S true n r) ⟶* z :=
  To.trans (y := R 148 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR148_0 {l r : Tape} {z : C} (h : R 147 (P false l) r ⟶* z) : R 148 l (P false r) ⟶* z :=
  To.trans (y := R 147 (P false l) r) (one rfl) h

theorem tR147_1 {l r : Tape} {z : C} (h : R 147 (P true l) r ⟶* z) : R 147 l (P true r) ⟶* z :=
  To.trans (y := R 147 (P true l) r) (one rfl) h

theorem sR147_1 {l r : Tape} {n : Nat} {z : C} (h : R 147 (S true n l) r ⟶* z) : R 147 l (S true n r) ⟶* z :=
  To.trans (y := R 147 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR147_0 {l r : Tape} {z : C} (h : R 0 (P false l) r ⟶* z) : R 147 l (P false r) ⟶* z :=
  To.trans (y := R 0 (P false l) r) (one rfl) h

theorem tR141_1 {l r : Tape} {z : C} (h : L 144 l (P true r) ⟶* z) : R 141 l (P true r) ⟶* z :=
  To.trans (y := L 144 l (P true r)) (one rfl) h

theorem tR49_1 {l r : Tape} {z : C} (h : L 86 l (P false r) ⟶* z) : R 49 l (P true r) ⟶* z :=
  To.trans (y := L 86 l (P false r)) (one rfl) h

theorem tL86_0 {l r : Tape} {z : C} (h : R 90 (P false l) r ⟶* z) : L 86 (P false l) r ⟶* z :=
  To.trans (y := R 90 (P false l) r) (one rfl) h

theorem tR90_0 {l r : Tape} {z : C} (h : R 90 (P true l) r ⟶* z) : R 90 l (P false r) ⟶* z :=
  To.trans (y := R 90 (P true l) r) (one rfl) h

theorem tR90_1 {l r : Tape} {z : C} (h : L 55 l (P true r) ⟶* z) : R 90 l (P true r) ⟶* z :=
  To.trans (y := L 55 l (P true r)) (one rfl) h

theorem tL55_1 {l r : Tape} {z : C} (h : R 91 (P false l) r ⟶* z) : L 55 (P true l) r ⟶* z :=
  To.trans (y := R 91 (P false l) r) (one rfl) h

theorem tR91_1 {l r : Tape} {z : C} (h : R 91 (P true l) r ⟶* z) : R 91 l (P true r) ⟶* z :=
  To.trans (y := R 91 (P true l) r) (one rfl) h

theorem sR91_1 {l r : Tape} {n : Nat} {z : C} (h : R 91 (S true n l) r ⟶* z) : R 91 l (S true n r) ⟶* z :=
  To.trans (y := R 91 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR91_0 {l r : Tape} {z : C} (h : R 92 (P true l) r ⟶* z) : R 91 l (P false r) ⟶* z :=
  To.trans (y := R 92 (P true l) r) (one rfl) h

theorem tR92_0 {l r : Tape} {z : C} (h : R 93 (P true l) r ⟶* z) : R 92 l (P false r) ⟶* z :=
  To.trans (y := R 93 (P true l) r) (one rfl) h

theorem tR93_0 {l r : Tape} {z : C} (h : L 75 l (P false r) ⟶* z) : R 93 l (P false r) ⟶* z :=
  To.trans (y := L 75 l (P false r)) (one rfl) h

theorem tL75_1 {l r : Tape} {z : C} (h : L 77 l (P false r) ⟶* z) : L 75 (P true l) r ⟶* z :=
  To.trans (y := L 77 l (P false r)) (one rfl) h

theorem tL86_1 {l r : Tape} {z : C} (h : R 87 (P true l) r ⟶* z) : L 86 (P true l) r ⟶* z :=
  To.trans (y := R 87 (P true l) r) (one rfl) h

theorem tR87_0 {l r : Tape} {z : C} (h : R 87 (P false l) r ⟶* z) : R 87 l (P false r) ⟶* z :=
  To.trans (y := R 87 (P false l) r) (one rfl) h

theorem tR87_1 {l r : Tape} {z : C} (h : R 88 (P true l) r ⟶* z) : R 87 l (P true r) ⟶* z :=
  To.trans (y := R 88 (P true l) r) (one rfl) h

theorem sR88_1 {l r : Tape} {n : Nat} {z : C} (h : R 88 (S true n l) r ⟶* z) : R 88 l (S true n r) ⟶* z :=
  To.trans (y := R 88 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR88_0 {l r : Tape} {z : C} (h : R 85 (P true l) r ⟶* z) : R 88 l (P false r) ⟶* z :=
  To.trans (y := R 85 (P true l) r) (one rfl) h

theorem tR85_0 {l r : Tape} {z : C} (h : R 89 (P false l) r ⟶* z) : R 85 l (P false r) ⟶* z :=
  To.trans (y := R 89 (P false l) r) (one rfl) h

theorem tR89_0 {l r : Tape} {z : C} (h : L 48 l (P false r) ⟶* z) : R 89 l (P false r) ⟶* z :=
  To.trans (y := L 48 l (P false r)) (one rfl) h

theorem tR49_0 {l r : Tape} {z : C} (h : L 49 l (P false r) ⟶* z) : R 49 l (P false r) ⟶* z :=
  To.trans (y := L 49 l (P false r)) (one rfl) h

theorem sL49_0 {l r : Tape} {n : Nat} {z : C} (h : L 49 l (S false n r) ⟶* z) : L 49 (S false n l) r ⟶* z :=
  To.trans (y := L 49 l (S false n r)) (pushL (w := false) (fun l r => one rfl) n l r) h

theorem tL49_1 {l r : Tape} {z : C} (h : L 86 l (P false r) ⟶* z) : L 49 (P true l) r ⟶* z :=
  To.trans (y := L 86 l (P false r)) (one rfl) h

theorem sR87_0 {l r : Tape} {n : Nat} {z : C} (h : R 87 (S false n l) r ⟶* z) : R 87 l (S false n r) ⟶* z :=
  To.trans (y := R 87 (S false n l) r) (pushR (w := false) (fun l r => one rfl) n l r) h

theorem sR90_0 {l r : Tape} {n : Nat} {z : C} (h : R 90 (S true n l) r ⟶* z) : R 90 l (S false n r) ⟶* z :=
  To.trans (y := R 90 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem sR23_1 {l r : Tape} {n : Nat} {z : C} (h : R 23 (S true n l) r ⟶* z) : R 23 l (S true n r) ⟶* z :=
  To.trans (y := R 23 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR22_0 {l r : Tape} {z : C} (h : R 79 (P true l) r ⟶* z) : R 22 l (P false r) ⟶* z :=
  To.trans (y := R 79 (P true l) r) (one rfl) h

theorem tR79_0 {l r : Tape} {z : C} (h : R 80 (P true l) r ⟶* z) : R 79 l (P false r) ⟶* z :=
  To.trans (y := R 80 (P true l) r) (one rfl) h

theorem tR80_0 {l r : Tape} {z : C} (h : R 81 (P true l) r ⟶* z) : R 80 l (P false r) ⟶* z :=
  To.trans (y := R 81 (P true l) r) (one rfl) h

theorem tR81_0 {l r : Tape} {z : C} (h : R 82 (P false l) r ⟶* z) : R 81 l (P false r) ⟶* z :=
  To.trans (y := R 82 (P false l) r) (one rfl) h

theorem tR82_0 {l r : Tape} {z : C} (h : L 83 l (P true r) ⟶* z) : R 82 l (P false r) ⟶* z :=
  To.trans (y := L 83 l (P true r)) (one rfl) h

theorem tL83_0 {l r : Tape} {z : C} (h : L 84 l (P false r) ⟶* z) : L 83 (P false l) r ⟶* z :=
  To.trans (y := L 84 l (P false r)) (one rfl) h

theorem tL84_1 {l r : Tape} {z : C} (h : L 84 l (P true r) ⟶* z) : L 84 (P true l) r ⟶* z :=
  To.trans (y := L 84 l (P true r)) (one rfl) h

theorem tL84_0 {l r : Tape} {z : C} (h : R 51 (P false l) r ⟶* z) : L 84 (P false l) r ⟶* z :=
  To.trans (y := R 51 (P false l) r) (one rfl) h

theorem tR51_1 {l r : Tape} {z : C} (h : R 85 (P true l) r ⟶* z) : R 51 l (P true r) ⟶* z :=
  To.trans (y := R 85 (P true l) r) (one rfl) h

theorem tR85_1 {l r : Tape} {z : C} (h : L 50 l (P false r) ⟶* z) : R 85 l (P true r) ⟶* z :=
  To.trans (y := L 50 l (P false r)) (one rfl) h

theorem tR50_1 {l r : Tape} {z : C} (h : L 50 l (P true r) ⟶* z) : R 50 l (P true r) ⟶* z :=
  To.trans (y := L 50 l (P true r)) (one rfl) h

theorem tR88_1 {l r : Tape} {z : C} (h : R 88 (P true l) r ⟶* z) : R 88 l (P true r) ⟶* z :=
  To.trans (y := R 88 (P true l) r) (one rfl) h

theorem tR89_1 {l r : Tape} {z : C} (h : R 20 (P true l) r ⟶* z) : R 89 l (P true r) ⟶* z :=
  To.trans (y := R 20 (P true l) r) (one rfl) h

theorem tR20_0 {l r : Tape} {z : C} (h : L 21 l (P true r) ⟶* z) : R 20 l (P false r) ⟶* z :=
  To.trans (y := L 21 l (P true r)) (one rfl) h

theorem tL21_1 {l r : Tape} {z : C} (h : L 83 l (P true r) ⟶* z) : L 21 (P true l) r ⟶* z :=
  To.trans (y := L 83 l (P true r)) (one rfl) h

theorem sL84_1 {l r : Tape} {n : Nat} {z : C} (h : L 84 l (S true n r) ⟶* z) : L 84 (S true n l) r ⟶* z :=
  To.trans (y := L 84 l (S true n r)) (pushL (w := true) (fun l r => one rfl) n l r) h

theorem tR93_1 {l r : Tape} {z : C} (h : R 94 (P true l) r ⟶* z) : R 93 l (P true r) ⟶* z :=
  To.trans (y := R 94 (P true l) r) (one rfl) h

theorem tR94_0 {l r : Tape} {z : C} (h : L 95 l (P false r) ⟶* z) : R 94 l (P false r) ⟶* z :=
  To.trans (y := L 95 l (P false r)) (one rfl) h

theorem tL95_1 {l r : Tape} {z : C} (h : L 95 l (P false r) ⟶* z) : L 95 (P true l) r ⟶* z :=
  To.trans (y := L 95 l (P false r)) (one rfl) h

theorem sL95_1 {l r : Tape} {n : Nat} {z : C} (h : L 95 l (S false n r) ⟶* z) : L 95 (S true n l) r ⟶* z :=
  To.trans (y := L 95 l (S false n r)) (pushL (w := false) (fun l r => one rfl) n l r) h

theorem tL95_0 {l r : Tape} {z : C} (h : R 96 (P false l) r ⟶* z) : L 95 (P false l) r ⟶* z :=
  To.trans (y := R 96 (P false l) r) (one rfl) h

theorem tR96_0 {l r : Tape} {z : C} (h : L 68 l (P true r) ⟶* z) : R 96 l (P false r) ⟶* z :=
  To.trans (y := L 68 l (P true r)) (one rfl) h

theorem tR20_1 {l r : Tape} {z : C} (h : L 21 l (P true r) ⟶* z) : R 20 l (P true r) ⟶* z :=
  To.trans (y := L 21 l (P true r)) (one rfl) h

theorem tR94_1 {l r : Tape} {z : C} (h : L 69 l (P false r) ⟶* z) : R 94 l (P true r) ⟶* z :=
  To.trans (y := L 69 l (P false r)) (one rfl) h

theorem tL69_1 {l r : Tape} {z : C} (h : L 69 l (P false r) ⟶* z) : L 69 (P true l) r ⟶* z :=
  To.trans (y := L 69 l (P false r)) (one rfl) h

theorem sL69_1 {l r : Tape} {n : Nat} {z : C} (h : L 69 l (S false n r) ⟶* z) : L 69 (S true n l) r ⟶* z :=
  To.trans (y := L 69 l (S false n r)) (pushL (w := false) (fun l r => one rfl) n l r) h

theorem tR92_1 {l r : Tape} {z : C} (h : R 80 (P true l) r ⟶* z) : R 92 l (P true r) ⟶* z :=
  To.trans (y := R 80 (P true l) r) (one rfl) h

theorem sR80_1 {l r : Tape} {n : Nat} {z : C} (h : R 80 (S true n l) r ⟶* z) : R 80 l (S true n r) ⟶* z :=
  To.trans (y := R 80 (S true n l) r) (pushR (w := true) (fun l r => one rfl) n l r) h

theorem tR81_1 {l r : Tape} {z : C} (h : R 82 (P false l) r ⟶* z) : R 81 l (P true r) ⟶* z :=
  To.trans (y := R 82 (P false l) r) (one rfl) h

theorem tR82_1 {l r : Tape} {z : C} (h : L 83 l (P true r) ⟶* z) : R 82 l (P true r) ⟶* z :=
  To.trans (y := L 83 l (P true r)) (one rfl) h

theorem tR68_0 {l r : Tape} {z : C} (h : L 99 l (P false r) ⟶* z) : R 68 l (P false r) ⟶* z :=
  To.trans (y := L 99 l (P false r)) (one rfl) h

theorem tR69_0 {l r : Tape} {z : C} (h : L 104 l (P false r) ⟶* z) : R 69 l (P false r) ⟶* z :=
  To.trans (y := L 104 l (P false r)) (one rfl) h

theorem tR144_1 {l r : Tape} {z : C} (h : R 145 (P false l) r ⟶* z) : R 144 l (P true r) ⟶* z :=
  To.trans (y := R 145 (P false l) r) (one rfl) h

theorem tR145_1 {l r : Tape} {z : C} (h : L 142 l (P true r) ⟶* z) : R 145 l (P true r) ⟶* z :=
  To.trans (y := L 142 l (P true r)) (one rfl) h

theorem tL142_0 {l r : Tape} {z : C} (h : L 142 l (P false r) ⟶* z) : L 142 (P false l) r ⟶* z :=
  To.trans (y := L 142 l (P false r)) (one rfl) h

theorem sL142_0 {l r : Tape} {n : Nat} {z : C} (h : L 142 l (S false n r) ⟶* z) : L 142 (S false n l) r ⟶* z :=
  To.trans (y := L 142 l (S false n r)) (pushL (w := false) (fun l r => one rfl) n l r) h

theorem tL142_1 {l r : Tape} {z : C} (h : L 143 l (P false r) ⟶* z) : L 142 (P true l) r ⟶* z :=
  To.trans (y := L 143 l (P false r)) (one rfl) h

theorem tL143_1 {l r : Tape} {z : C} (h : R 144 (P true l) r ⟶* z) : L 143 (P true l) r ⟶* z :=
  To.trans (y := R 144 (P true l) r) (one rfl) h

theorem tR144_0 {l r : Tape} {z : C} (h : R 144 (P false l) r ⟶* z) : R 144 l (P false r) ⟶* z :=
  To.trans (y := R 144 (P false l) r) (one rfl) h

theorem sR144_0 {l r : Tape} {n : Nat} {z : C} (h : R 144 (S false n l) r ⟶* z) : R 144 l (S false n r) ⟶* z :=
  To.trans (y := R 144 (S false n l) r) (pushR (w := false) (fun l r => one rfl) n l r) h

theorem tR145_0 {l r : Tape} {z : C} (h : R 149 (P false l) r ⟶* z) : R 145 l (P false r) ⟶* z :=
  To.trans (y := R 149 (P false l) r) (one rfl) h

theorem tL143_0 {l r : Tape} {z : C} (h : L 136 l (P false r) ⟶* z) : L 143 (P false l) r ⟶* z :=
  To.trans (y := L 136 l (P false r)) (one rfl) h

theorem tL136_1 {l r : Tape} {z : C} (h : R 146 (P false l) r ⟶* z) : L 136 (P true l) r ⟶* z :=
  To.trans (y := R 146 (P false l) r) (one rfl) h

theorem tR146_0 {l r : Tape} {z : C} (h : R 146 (P false l) r ⟶* z) : R 146 l (P false r) ⟶* z :=
  To.trans (y := R 146 (P false l) r) (one rfl) h

theorem sR146_0 {l r : Tape} {n : Nat} {z : C} (h : R 146 (S false n l) r ⟶* z) : R 146 l (S false n r) ⟶* z :=
  To.trans (y := R 146 (S false n l) r) (pushR (w := false) (fun l r => one rfl) n l r) h

theorem tR146_1 {l r : Tape} {z : C} (h : R 10 (P false l) r ⟶* z) : R 146 l (P true r) ⟶* z :=
  To.trans (y := R 10 (P false l) r) (one rfl) h

theorem sR10_1 {l r : Tape} {n : Nat} {z : C} (h : R 10 (S false n l) r ⟶* z) : R 10 l (S true n r) ⟶* z :=
  To.trans (y := R 10 (S false n l) r) (pushR (w := false) (fun l r => one rfl) n l r) h

theorem tR10_0 {l r : Tape} {z : C} (h : L 11 l (P false r) ⟶* z) : R 10 l (P false r) ⟶* z :=
  To.trans (y := L 11 l (P false r)) (one rfl) h

end M149
