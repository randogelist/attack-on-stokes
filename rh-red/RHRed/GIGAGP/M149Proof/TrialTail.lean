import RHRed.GIGAGP.M149Proof.Symbolic
import RHRed.GIGAGP.M149Proof.Edges

/-! Return paths for the two outcomes of trial division. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace GPArithmetic.M149.Machine.Symbolic

theorem trialPrimeTail (q r x y a n p : ℕ) (hq : 2 ≤ q) (hn : 0 < n) (hp : 2 ≤ p) :
    Route (fun l z => L 68 (false :: bits true (p+1) (side [q,n+1,1,a+1,y+1,x+1,r+1] l))
      (true :: bits false z [])) (powering q r x y a 0 n p) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  clear hn hp
  apply by_moves
  intro l z
  refine ⟨l, z, ?_⟩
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
  refine (LL edge53_0 _ _).trans ?_
  simp only [powering, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

theorem trialCompositeTail (q r x y a n p : ℕ) (hq : 2 ≤ q) (hn : 0 < n) (hp : 2 ≤ p) :
    Route (fromRight 104 [q,n+1,1,a+1,y+1,x+1,r+1] p []) (candidate q r x y a n p) := by
  obtain ⟨q, rfl⟩ : ∃ u, q = u + 2 := ⟨q-2, by omega⟩
  clear hn hp
  apply by_moves
  intro l z
  refine ⟨l, z, ?_⟩
  refine (RL edge104_1 _ _).trans ?_
  refine (crossL edge104_1 p _ _).trans ?_
  refine (LL edge104_0 _ _).trans ?_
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
  simp only [candidate, fromLeft, fromRight, side, R, L_cons, bits_zero, bits_one, bits_two, bits_two_more, bits_succ, bits_flip, bits_join]
  exact Moves.refl _

#print axioms trialPrimeTail
#print axioms trialCompositeTail

end GPArithmetic.M149.Machine.Symbolic
