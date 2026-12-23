import RHRed.GIGAGP.M149Proof.Symbolic
import RHRed.GIGAGP.M149Proof.Edges

/-! Physical register transitions. Each path uses either a single binary
instruction or a sweep proved by induction for arbitrary lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

namespace GPArithmetic.M149.Machine.Symbolic

theorem prepMore (q r x h n p : ℕ) (hq : 2 ≤ q) :
    Route (distribute q r x h (n+1) p) (distribute q r x (h+1) n (p+1)) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, (z - 1), ?_⟩
  refine (RR edge0_1 _ _).trans ?_
  refine (RL edge36_1 _ _).trans ?_
  refine (LL edge41_1 _ _).trans ?_
  refine (LR edge41_0 _ _).trans ?_
  refine (RR edge42_0 _ _).trans ?_
  refine (RR edge43_1 _ _).trans ?_
  refine (crossR edge43_1 n _ _).trans ?_
  refine (RR edge43_0 _ _).trans ?_
  refine (RR edge31_1 _ _).trans ?_
  refine (RR edge31_1 _ _).trans ?_
  refine (crossR edge31_1 q _ _).trans ?_
  refine (RR edge31_0 _ _).trans ?_
  refine (RR edge29_1 _ _).trans ?_
  refine (crossR edge29_1 p _ _).trans ?_
  refine (RLblank edge29_0 _ _).trans ?_
  refine (crossL edge30_1 p _ _).trans ?_
  refine (LL edge30_1 _ _).trans ?_
  refine (LL edge30_0 _ _).trans ?_
  refine (crossL edge33_1 q _ _).trans ?_
  refine (LL edge33_1 _ _).trans ?_
  refine (LL edge33_1 _ _).trans ?_
  refine (LL edge33_0 _ _).trans ?_
  refine (crossL edge32_1 n _ _).trans ?_
  refine (LL edge32_1 _ _).trans ?_
  refine (LR edge32_0 _ _).trans ?_
  simp only [distribute, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem prepDone (q r x n : ℕ) (hq : 2 ≤ q) :
    Route (distribute q r x n 0 n) (selectPass q r x n) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨((((l - 1) - 1) + 1) + 1), z, ?_⟩
  refine (RR edge0_1 _ _).trans ?_
  refine (RL edge36_0 _ _).trans ?_
  refine (LL edge37_1 _ _).trans ?_
  refine (LL edge37_0 _ _).trans ?_
  refine (LL edge38_1 _ _).trans ?_
  refine (crossL edge37_1 n _ _).trans ?_
  refine (LL edge37_0 _ _).trans ?_
  refine (LL edge38_1 _ _).trans ?_
  refine (LL edge37_0 _ _).trans ?_
  refine (LL edge38_1 _ _).trans ?_
  refine (LL edge37_0 _ _).trans ?_
  refine (LL edge38_1 _ _).trans ?_
  refine (crossL edge37_1 x _ _).trans ?_
  refine (LL edge37_0 _ _).trans ?_
  refine (LL edge38_1 _ _).trans ?_
  refine (crossL edge37_1 r _ _).trans ?_
  refine (LLblank edge37_0 _ _).trans ?_
  refine (LRblank edge38_0 _ _).trans ?_
  refine (RR edge39_0 _ _).trans ?_
  refine (turnR 40 r _ _).trans ?_
  simp only [distribute, selectPass, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem finalPass (q x n : ℕ) (hq : 2 ≤ q) :
    Route (selectPass q 0 x n) (doubling q (x+1) n 0 n) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨((l - 1) - 1), z, ?_⟩
  refine (RR edge40_1 _ _).trans ?_
  refine (RR edge44_0 _ _).trans ?_
  refine (RR edge1_1 _ _).trans ?_
  refine (crossR edge1_1 x _ _).trans ?_
  refine (RL edge1_0 _ _).trans ?_
  refine (turnL 2 x _ _).trans ?_
  refine (LR edge2_1 _ _).trans ?_
  refine (RL edge51_0 _ _).trans ?_
  refine (LL edge52_1 _ _).trans ?_
  refine (crossL edge52_1 x _ _).trans ?_
  refine (LR edge52_0 _ _).trans ?_
  refine (turnR 5 x _ _).trans ?_
  refine (RL edge5_1 _ _).trans ?_
  refine (LL edge53_1 _ _).trans ?_
  refine (LL edge53_1 _ _).trans ?_
  refine (LLblank edge53_0 _ _).trans ?_
  refine (LRblank edge54_0 _ _).trans ?_
  refine (RR edge55_0 _ _).trans ?_
  refine (RR edge59_1 _ _).trans ?_
  refine (RR edge59_1 _ _).trans ?_
  refine (RR edge59_0 _ _).trans ?_
  refine (crossR edge58_1 x _ _).trans ?_
  refine (RR edge58_1 _ _).trans ?_
  refine (RR edge58_1 _ _).trans ?_
  refine (RR edge58_0 _ _).trans ?_
  refine (RR edge57_1 _ _).trans ?_
  refine (RR edge57_0 _ _).trans ?_
  refine (RR edge56_1 _ _).trans ?_
  refine (crossR edge56_1 n _ _).trans ?_
  refine (RL edge56_0 _ _).trans ?_
  refine (turnL 7 n _ _).trans ?_
  simp only [selectPass, doubling, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem doubleMore (q y h n p : ℕ) (hq : 2 ≤ q) :
    Route (doubling q y (h+1) n p) (doubling q y h (n+1) (p+1)) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, (z - 1), ?_⟩
  refine (RL edge7_1 _ _).trans ?_
  refine (LR edge60_1 _ _).trans ?_
  refine (RR edge64_1 _ _).trans ?_
  refine (RR edge64_0 _ _).trans ?_
  refine (RR edge67_1 _ _).trans ?_
  refine (crossR edge67_1 n _ _).trans ?_
  refine (RR edge67_0 _ _).trans ?_
  refine (RR edge66_1 _ _).trans ?_
  refine (RR edge66_1 _ _).trans ?_
  refine (crossR edge66_1 q _ _).trans ?_
  refine (RR edge66_0 _ _).trans ?_
  refine (RR edge65_1 _ _).trans ?_
  refine (crossR edge65_1 p _ _).trans ?_
  refine (RLblank edge65_0 _ _).trans ?_
  refine (crossL edge108_1 p _ _).trans ?_
  refine (LL edge108_1 _ _).trans ?_
  refine (LL edge108_0 _ _).trans ?_
  refine (crossL edge107_1 q _ _).trans ?_
  refine (LL edge107_1 _ _).trans ?_
  refine (LL edge107_1 _ _).trans ?_
  refine (LL edge107_0 _ _).trans ?_
  refine (crossL edge6_1 n _ _).trans ?_
  refine (LL edge6_1 _ _).trans ?_
  refine (LL edge6_1 _ _).trans ?_
  refine (LL edge6_0 _ _).trans ?_
  simp only [doubling, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem doubleDone (q y n p : ℕ) (hq : 2 ≤ q) :
    Route (doubling q y 0 n p) (makeCount q 0 1 y 0 n p) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, ((((z - 1) - 1) + 1) + 1), ?_⟩
  refine (RL edge7_1 _ _).trans ?_
  refine (LR edge60_0 _ _).trans ?_
  refine (RR edge61_1 _ _).trans ?_
  refine (RR edge61_0 _ _).trans ?_
  refine (RR edge62_1 _ _).trans ?_
  refine (crossR edge61_1 n _ _).trans ?_
  refine (RR edge61_0 _ _).trans ?_
  refine (RR edge62_1 _ _).trans ?_
  refine (RR edge61_1 _ _).trans ?_
  refine (crossR edge61_1 q _ _).trans ?_
  refine (RR edge61_0 _ _).trans ?_
  refine (RR edge62_1 _ _).trans ?_
  refine (crossR edge61_1 p _ _).trans ?_
  refine (RRblank edge61_0 _ _).trans ?_
  refine (RLblank edge62_0 _ _).trans ?_
  refine (LL edge63_0 _ _).trans ?_
  refine (turnL 8 p _ _).trans ?_
  simp only [doubling, makeCount, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem restoreMore (q r x y a h n p : ℕ) (hq : 2 ≤ q) :
    Route (restoring q r x y a (h+1) n p) (restoring q r x y a h (n+1) p) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, z, ?_⟩
  refine (RL edge13_1 _ _).trans ?_
  refine (LR edge109_1 _ _).trans ?_
  refine (RR edge11_1 _ _).trans ?_
  refine (RL edge11_0 _ _).trans ?_
  refine (LL edge12_0 _ _).trans ?_
  simp only [restoring, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem restoreDone (q r x y a n p : ℕ) (hq : 2 ≤ q) :
    Route (restoring q r x y a 0 n p) (makeCount q r x y a n p) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, ((((z - 1) - 1) + 1) + 1), ?_⟩
  refine (RL edge13_1 _ _).trans ?_
  refine (LR edge109_0 _ _).trans ?_
  refine (RR edge61_1 _ _).trans ?_
  refine (RR edge61_0 _ _).trans ?_
  refine (RR edge62_1 _ _).trans ?_
  refine (crossR edge61_1 n _ _).trans ?_
  refine (RR edge61_0 _ _).trans ?_
  refine (RR edge62_1 _ _).trans ?_
  refine (RR edge61_1 _ _).trans ?_
  refine (crossR edge61_1 q _ _).trans ?_
  refine (RR edge61_0 _ _).trans ?_
  refine (RR edge62_1 _ _).trans ?_
  refine (crossR edge61_1 p _ _).trans ?_
  refine (RRblank edge61_0 _ _).trans ?_
  refine (RLblank edge62_0 _ _).trans ?_
  refine (LL edge63_0 _ _).trans ?_
  refine (turnL 8 p _ _).trans ?_
  simp only [restoring, makeCount, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem makeMore (q r x y a n p : ℕ) (hq : 2 ≤ q) :
    Route (makeCount q r x y a n (p+1)) (adding q r x y a 0 n p) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, (z + 1), ?_⟩
  refine (RL edge8_1 _ _).trans ?_
  refine (LR edge105_1 _ _).trans ?_
  refine (RL edge83_1 _ _).trans ?_
  refine (LL edge106_1 _ _).trans ?_
  refine (crossL edge106_1 p _ _).trans ?_
  refine (LL edge106_0 _ _).trans ?_
  refine (LL edge15_1 _ _).trans ?_
  refine (LL edge15_1 _ _).trans ?_
  refine (crossL edge15_1 q _ _).trans ?_
  refine (LL edge15_0 _ _).trans ?_
  simp only [makeCount, adding, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem makeDone (q r x y a n : ℕ) (hq : 2 ≤ q) :
    Route (makeCount q r x y a n 0) (candidate q r x y a n 0) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, z, ?_⟩
  refine (RL edge8_1 _ _).trans ?_
  refine (LL edge105_0 _ _).trans ?_
  refine (LL edge103_1 _ _).trans ?_
  refine (LL edge103_1 _ _).trans ?_
  refine (crossL edge103_1 q _ _).trans ?_
  refine (LL edge103_0 _ _).trans ?_
  refine (LL edge102_1 _ _).trans ?_
  refine (crossL edge102_1 n _ _).trans ?_
  refine (LL edge102_0 _ _).trans ?_
  refine (LL edge101_1 _ _).trans ?_
  refine (LL edge101_0 _ _).trans ?_
  refine (LL edge100_1 _ _).trans ?_
  refine (crossL edge100_1 a _ _).trans ?_
  refine (LR edge100_0 _ _).trans ?_
  refine (turnR 79 a _ _).trans ?_
  simp only [makeCount, candidate, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem addMore (q r x y a h n p : ℕ) (hq : 2 ≤ q) :
    Route (adding q r x y a h (n+1) p) (adding q r x y (a+1) (h+1) n p) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, (((z - 1) - 1) + 1), ?_⟩
  refine (RL edge16_1 _ _).trans ?_
  refine (LL edge12_1 _ _).trans ?_
  refine (crossL edge126_1 n _ _).trans ?_
  refine (LR edge126_0 _ _).trans ?_
  refine (turnR 125 n _ _).trans ?_
  refine (RL edge125_1 _ _).trans ?_
  refine (LL edge125_0 _ _).trans ?_
  refine (LL edge128_1 _ _).trans ?_
  refine (crossL edge128_1 h _ _).trans ?_
  refine (LL edge128_0 _ _).trans ?_
  refine (LR edge127_1 _ _).trans ?_
  refine (RR edge127_0 _ _).trans ?_
  refine (turnR 140 h _ _).trans ?_
  refine (RR edge140_1 _ _).trans ?_
  refine (crossR edge127_1 h _ _).trans ?_
  refine (RR edge127_1 _ _).trans ?_
  refine (RR edge127_0 _ _).trans ?_
  refine (turnR 140 n _ _).trans ?_
  refine (RR edge140_1 _ _).trans ?_
  refine (crossR edge127_1 n _ _).trans ?_
  refine (RR edge127_0 _ _).trans ?_
  refine (RR edge140_1 _ _).trans ?_
  refine (RR edge127_1 _ _).trans ?_
  refine (crossR edge127_1 q _ _).trans ?_
  refine (RR edge127_0 _ _).trans ?_
  refine (RR edge140_1 _ _).trans ?_
  refine (crossR edge127_1 p _ _).trans ?_
  refine (RRblank edge127_0 _ _).trans ?_
  refine (RLblank edge140_0 _ _).trans ?_
  refine (LL edge106_1 _ _).trans ?_
  refine (crossL edge106_1 p _ _).trans ?_
  refine (LL edge106_0 _ _).trans ?_
  refine (LL edge15_1 _ _).trans ?_
  refine (crossL edge15_1 q _ _).trans ?_
  refine (LL edge15_1 _ _).trans ?_
  refine (LL edge15_0 _ _).trans ?_
  simp only [adding, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem addDone (q r x y a h p : ℕ) (hq : 2 ≤ q) :
    Route (adding q r x y a h 0 p) (restoring q r x y a h 0 p) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, z, ?_⟩
  refine (RL edge16_1 _ _).trans ?_
  refine (LL edge12_0 _ _).trans ?_
  simp only [adding, restoring, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem powerMore (q r x y a h n p : ℕ) (hq : 2 ≤ q) :
    Route (powering q r x y (a+1) h n p) (multiplying q r x y a (h+1) n p 0) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨((((l - 1) - 1) + 1) + 1), z, ?_⟩
  refine (RL edge54_1 _ _).trans ?_
  refine (LR edge113_1 _ _).trans ?_
  refine (RR edge118_1 _ _).trans ?_
  refine (RL edge118_0 _ _).trans ?_
  refine (LL edge116_0 _ _).trans ?_
  refine (LL edge73_1 _ _).trans ?_
  refine (crossL edge73_1 a _ _).trans ?_
  refine (LL edge73_0 _ _).trans ?_
  refine (LL edge74_1 _ _).trans ?_
  refine (crossL edge73_1 y _ _).trans ?_
  refine (LL edge73_0 _ _).trans ?_
  refine (LL edge74_1 _ _).trans ?_
  refine (crossL edge73_1 x _ _).trans ?_
  refine (LL edge73_0 _ _).trans ?_
  refine (LL edge74_1 _ _).trans ?_
  refine (crossL edge73_1 r _ _).trans ?_
  refine (LLblank edge73_0 _ _).trans ?_
  refine (LRblank edge74_0 _ _).trans ?_
  refine (RR edge75_0 _ _).trans ?_
  refine (crossR edge78_1 r _ _).trans ?_
  refine (RR edge78_1 _ _).trans ?_
  refine (RR edge78_0 _ _).trans ?_
  refine (turnR 42 x _ _).trans ?_
  simp only [powering, multiplying, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem powerDone (q r x y h n p : ℕ) (hq : 2 ≤ q) :
    Route (powering q r x y 0 h n p) (candidate q r x y h n p) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, ((((((z - 1) - 1) + 1) + 1) + 1) + 1), ?_⟩
  refine (RL edge54_1 _ _).trans ?_
  refine (LR edge113_0 _ _).trans ?_
  refine (RR edge116_1 _ _).trans ?_
  refine (RR edge115_0 _ _).trans ?_
  refine (RR edge114_1 _ _).trans ?_
  refine (crossR edge114_1 h _ _).trans ?_
  refine (RL edge114_0 _ _).trans ?_
  refine (turnL 96 h _ _).trans ?_
  refine (LL edge96_1 _ _).trans ?_
  refine (turnL 115 h _ _).trans ?_
  refine (LR edge115_1 _ _).trans ?_
  refine (RR edge117_1 _ _).trans ?_
  refine (RR edge117_0 _ _).trans ?_
  refine (RR edge63_1 _ _).trans ?_
  refine (crossR edge117_1 n _ _).trans ?_
  refine (RR edge117_0 _ _).trans ?_
  refine (RR edge63_1 _ _).trans ?_
  refine (RR edge117_1 _ _).trans ?_
  refine (crossR edge117_1 q _ _).trans ?_
  refine (RR edge117_0 _ _).trans ?_
  refine (RR edge63_1 _ _).trans ?_
  refine (crossR edge117_1 p _ _).trans ?_
  refine (RR edge117_0 _ _).trans ?_
  refine (RR edge63_1 _ _).trans ?_
  refine (RRblank edge117_0 _ _).trans ?_
  refine (RLblank edge63_0 _ _).trans ?_
  refine (LL edge8_0 _ _).trans ?_
  refine (LL edge9_1 _ _).trans ?_
  refine (LL edge69_0 _ _).trans ?_
  refine (crossL edge104_1 p _ _).trans ?_
  refine (LL edge104_1 _ _).trans ?_
  refine (LL edge104_0 _ _).trans ?_
  refine (crossL edge103_1 q _ _).trans ?_
  refine (LL edge103_1 _ _).trans ?_
  refine (LL edge103_1 _ _).trans ?_
  refine (LL edge103_0 _ _).trans ?_
  refine (crossL edge102_1 n _ _).trans ?_
  refine (LL edge102_1 _ _).trans ?_
  refine (LL edge102_0 _ _).trans ?_
  refine (LL edge101_1 _ _).trans ?_
  refine (LL edge101_0 _ _).trans ?_
  refine (crossL edge100_1 h _ _).trans ?_
  refine (LL edge100_1 _ _).trans ?_
  refine (LR edge100_0 _ _).trans ?_
  simp only [powering, candidate, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem multiplyDone (q r y a h n p d : ℕ) (hq : 2 ≤ q) :
    Route (multiplying q r 0 y a h n p d) (transferProduct q r 0 y a h n p d) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, ((((z - 1) - 1) + 1) + 1), ?_⟩
  refine (RR edge42_1 _ _).trans ?_
  refine (RR edge110_0 _ _).trans ?_
  refine (RR edge111_1 _ _).trans ?_
  refine (crossR edge111_1 y _ _).trans ?_
  refine (RR edge111_0 _ _).trans ?_
  refine (RR edge112_1 _ _).trans ?_
  refine (crossR edge111_1 a _ _).trans ?_
  refine (RR edge111_0 _ _).trans ?_
  refine (RR edge112_1 _ _).trans ?_
  refine (crossR edge111_1 h _ _).trans ?_
  refine (RR edge111_0 _ _).trans ?_
  refine (RR edge112_1 _ _).trans ?_
  refine (crossR edge111_1 n _ _).trans ?_
  refine (RR edge111_0 _ _).trans ?_
  refine (RR edge112_1 _ _).trans ?_
  refine (RR edge111_1 _ _).trans ?_
  refine (crossR edge111_1 q _ _).trans ?_
  refine (RR edge111_0 _ _).trans ?_
  refine (RR edge112_1 _ _).trans ?_
  refine (crossR edge111_1 p _ _).trans ?_
  refine (RR edge111_0 _ _).trans ?_
  refine (RR edge112_1 _ _).trans ?_
  refine (crossR edge111_1 d _ _).trans ?_
  refine (RRblank edge111_0 _ _).trans ?_
  refine (RLblank edge112_0 _ _).trans ?_
  refine (LL edge3_0 _ _).trans ?_
  refine (turnL 4 d _ _).trans ?_
  simp only [multiplying, transferProduct, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem productMore (q r x y a h n p d : ℕ) (hq : 2 ≤ q) :
    Route (transferProduct q r x y a h n p (d+1)) (transferProduct q r (x+1) y a h n p d) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨(((((l - 1) - 1) + 1) + 1) + 1), (((z - 1) - 1) + 1), ?_⟩
  refine (RL edge4_1 _ _).trans ?_
  refine (LL edge68_1 _ _).trans ?_
  refine (crossL edge130_1 d _ _).trans ?_
  refine (LR edge130_0 _ _).trans ?_
  refine (turnR 129 d _ _).trans ?_
  refine (RL edge129_1 _ _).trans ?_
  refine (LL edge129_0 _ _).trans ?_
  refine (LL edge131_1 _ _).trans ?_
  refine (crossL edge130_1 p _ _).trans ?_
  refine (LR edge130_0 _ _).trans ?_
  refine (turnR 129 p _ _).trans ?_
  refine (RL edge129_1 _ _).trans ?_
  refine (LL edge129_0 _ _).trans ?_
  refine (LL edge131_1 _ _).trans ?_
  refine (LL edge130_1 _ _).trans ?_
  refine (crossL edge130_1 q _ _).trans ?_
  refine (LR edge130_0 _ _).trans ?_
  refine (turnR 129 q _ _).trans ?_
  refine (RL edge129_1 _ _).trans ?_
  refine (LL edge129_0 _ _).trans ?_
  refine (LL edge131_1 _ _).trans ?_
  refine (crossL edge130_1 n _ _).trans ?_
  refine (LR edge130_0 _ _).trans ?_
  refine (turnR 129 n _ _).trans ?_
  refine (RL edge129_1 _ _).trans ?_
  refine (LL edge129_0 _ _).trans ?_
  refine (LL edge131_1 _ _).trans ?_
  refine (crossL edge130_1 h _ _).trans ?_
  refine (LR edge130_0 _ _).trans ?_
  refine (turnR 129 h _ _).trans ?_
  refine (RL edge129_1 _ _).trans ?_
  refine (LL edge129_0 _ _).trans ?_
  refine (LL edge131_1 _ _).trans ?_
  refine (crossL edge130_1 a _ _).trans ?_
  refine (LR edge130_0 _ _).trans ?_
  refine (turnR 129 a _ _).trans ?_
  refine (RL edge129_1 _ _).trans ?_
  refine (LL edge129_0 _ _).trans ?_
  refine (LL edge131_1 _ _).trans ?_
  refine (crossL edge130_1 y _ _).trans ?_
  refine (LR edge130_0 _ _).trans ?_
  refine (turnR 129 y _ _).trans ?_
  refine (RL edge129_1 _ _).trans ?_
  refine (LL edge129_0 _ _).trans ?_
  refine (LL edge131_1 _ _).trans ?_
  refine (crossL edge130_1 x _ _).trans ?_
  refine (LR edge130_0 _ _).trans ?_
  refine (turnR 129 x _ _).trans ?_
  refine (RL edge129_1 _ _).trans ?_
  refine (LL edge129_0 _ _).trans ?_
  refine (LL edge131_1 _ _).trans ?_
  refine (crossL edge130_1 r _ _).trans ?_
  refine (LRblank edge130_0 _ _).trans ?_
  refine (turnR 129 r _ _).trans ?_
  refine (RL edge129_1 _ _).trans ?_
  refine (LL edge129_0 _ _).trans ?_
  refine (LRblank edge131_0 _ _).trans ?_
  refine (RR edge132_1 _ _).trans ?_
  refine (RR edge132_0 _ _).trans ?_
  refine (crossR edge134_1 r _ _).trans ?_
  refine (RR edge134_1 _ _).trans ?_
  refine (RR edge134_0 _ _).trans ?_
  refine (crossR edge133_1 x _ _).trans ?_
  refine (RR edge133_1 _ _).trans ?_
  refine (RR edge133_0 _ _).trans ?_
  refine (turnR 3 y _ _).trans ?_
  refine (RR edge3_1 _ _).trans ?_
  refine (crossR edge133_1 y _ _).trans ?_
  refine (RR edge133_0 _ _).trans ?_
  refine (turnR 3 a _ _).trans ?_
  refine (RR edge3_1 _ _).trans ?_
  refine (crossR edge133_1 a _ _).trans ?_
  refine (RR edge133_0 _ _).trans ?_
  refine (turnR 3 h _ _).trans ?_
  refine (RR edge3_1 _ _).trans ?_
  refine (crossR edge133_1 h _ _).trans ?_
  refine (RR edge133_0 _ _).trans ?_
  refine (turnR 3 n _ _).trans ?_
  refine (RR edge3_1 _ _).trans ?_
  refine (crossR edge133_1 n _ _).trans ?_
  refine (RR edge133_0 _ _).trans ?_
  refine (turnR 3 q _ _).trans ?_
  refine (RR edge3_1 _ _).trans ?_
  refine (crossR edge133_1 q _ _).trans ?_
  refine (RR edge133_1 _ _).trans ?_
  refine (RR edge133_0 _ _).trans ?_
  refine (turnR 3 p _ _).trans ?_
  refine (RR edge3_1 _ _).trans ?_
  refine (crossR edge133_1 p _ _).trans ?_
  refine (RR edge133_0 _ _).trans ?_
  refine (turnR 3 d _ _).trans ?_
  refine (RR edge3_1 _ _).trans ?_
  refine (crossR edge133_1 d _ _).trans ?_
  refine (RRblank edge133_0 _ _).trans ?_
  refine (RLblank edge3_0 _ _).trans ?_
  simp only [transferProduct, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem productDone (q r x y a h n p : ℕ) (hq : 2 ≤ q) :
    Route (transferProduct q r x y a h n p 0) (powering q r x y a h n p) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, z, ?_⟩
  refine (RL edge4_1 _ _).trans ?_
  refine (LL edge68_0 _ _).trans ?_
  refine (LL edge99_1 _ _).trans ?_
  refine (crossL edge99_1 p _ _).trans ?_
  refine (LL edge99_0 _ _).trans ?_
  refine (LL edge98_1 _ _).trans ?_
  refine (LL edge98_1 _ _).trans ?_
  refine (crossL edge98_1 q _ _).trans ?_
  refine (LL edge98_0 _ _).trans ?_
  refine (LL edge97_1 _ _).trans ?_
  refine (crossL edge97_1 n _ _).trans ?_
  refine (LL edge97_0 _ _).trans ?_
  refine (LL edge53_1 _ _).trans ?_
  refine (crossL edge53_1 h _ _).trans ?_
  refine (LL edge53_0 _ _).trans ?_
  simp only [transferProduct, powering, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem endPass (q r x y n p : ℕ) (hq : 2 ≤ q) :
    Route (candidate q r x y 0 n p) (passEnd q r x y n) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨((((l - 1) - 1) + 1) + 1), (((z - 1) + p) + 1), ?_⟩
  refine (RR edge79_1 _ _).trans ?_
  refine (RR edge119_0 _ _).trans ?_
  refine (RR edge124_1 _ _).trans ?_
  refine (RR edge124_0 _ _).trans ?_
  refine (RR edge123_1 _ _).trans ?_
  refine (crossR edge123_1 n _ _).trans ?_
  refine (RR edge123_0 _ _).trans ?_
  refine (RR edge122_1 _ _).trans ?_
  refine (RR edge122_1 _ _).trans ?_
  refine (crossR edge122_1 q _ _).trans ?_
  refine (RR edge122_0 _ _).trans ?_
  refine (RR edge120_1 _ _).trans ?_
  refine (crossR edge120_1 p _ _).trans ?_
  refine (RLblank edge120_0 _ _).trans ?_
  refine (crossL edge121_1 p _ _).trans ?_
  refine (LL edge121_1 _ _).trans ?_
  refine (LR edge121_0 _ _).trans ?_
  refine (RL edge135_0 _ _).trans ?_
  refine (LL edge136_0 _ _).trans ?_
  refine (crossL edge137_1 q _ _).trans ?_
  refine (LL edge137_1 _ _).trans ?_
  refine (LL edge137_1 _ _).trans ?_
  refine (LL edge137_0 _ _).trans ?_
  refine (turnL 39 n _ _).trans ?_
  refine (LL edge39_1 _ _).trans ?_
  refine (crossL edge137_1 n _ _).trans ?_
  refine (LL edge137_0 _ _).trans ?_
  refine (LL edge39_1 _ _).trans ?_
  refine (LL edge137_0 _ _).trans ?_
  refine (LL edge39_1 _ _).trans ?_
  refine (LL edge137_0 _ _).trans ?_
  refine (LL edge39_1 _ _).trans ?_
  refine (crossL edge137_1 y _ _).trans ?_
  refine (LL edge137_0 _ _).trans ?_
  refine (LL edge39_1 _ _).trans ?_
  refine (crossL edge137_1 x _ _).trans ?_
  refine (LL edge137_0 _ _).trans ?_
  refine (LL edge39_1 _ _).trans ?_
  refine (crossL edge137_1 r _ _).trans ?_
  refine (LLblank edge137_0 _ _).trans ?_
  refine (LRblank edge39_0 _ _).trans ?_
  refine (RR edge40_0 _ _).trans ?_
  refine (crossR edge139_1 r _ _).trans ?_
  refine (RR edge139_1 _ _).trans ?_
  refine (RR edge139_0 _ _).trans ?_
  refine (crossR edge138_1 x _ _).trans ?_
  refine (RR edge138_1 _ _).trans ?_
  refine (RR edge138_0 _ _).trans ?_
  refine (turnR 135 y _ _).trans ?_
  simp only [candidate, passEnd, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem repeatPass (q r x n : ℕ) (hq : 2 ≤ q) :
    Route (passEnd q r x 0 n) (distribute q r x 0 n 0) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  apply by_moves
  intro l z
  refine ⟨l, z, ?_⟩
  refine (RR edge135_1 _ _).trans ?_
  refine (RR edge141_0 _ _).trans ?_
  refine (RR edge148_1 _ _).trans ?_
  refine (RR edge148_0 _ _).trans ?_
  refine (RR edge147_1 _ _).trans ?_
  refine (RR edge147_0 _ _).trans ?_
  simp only [passEnd, distribute, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

#print axioms productMore
#print axioms endPass
end GPArithmetic.M149.Machine.Symbolic
