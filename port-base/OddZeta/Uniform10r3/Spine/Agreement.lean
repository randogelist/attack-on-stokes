import OddZeta.Uniform10r3.Spine.Reflections

/-! Agreement of a finite functional with the differentiated partial sums.
Linearity uses only regularity to the right of M. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

def SmoothTail (r t : ℕ) (G : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, (M t : ℝ) < x → ContDiffAt ℝ (↑(r - 1 : ℕ)) G x

def tested (G : ℝ → ℝ) (P : Poly) (x : ℝ) : ℝ :=
  G x * (P.eval x - P.eval (-x))

def partialTest (r t : ℕ) (F : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, iteratedDeriv (r - 1) F (endpoint t j)

def Matches (r t : ℕ) (G : ℝ → ℝ) (L : DualP) (P : Poly) : Prop :=
  Tendsto (partialTest r t (tested G P)) atTop
    (𝓝 (2 * (Nat.factorial (r - 1) : ℝ) * L P))

theorem partialTest_congr (r t : ℕ) {F G : ℝ → ℝ}
    (h : ∀ x : ℝ, (M t : ℝ) < x → F x = G x) :
    partialTest r t F = partialTest r t G := by
  funext N
  unfold partialTest
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : F =ᶠ[𝓝 (endpoint t j)] G :=
    (eventually_gt_nhds (endpoint_gt t j)).mono fun x hx => h x hx
  exact he.iteratedDeriv_eq (r - 1)

private theorem match_trivial (r t : ℕ) (G : ℝ → ℝ) (L : DualP) (P : Poly)
    (he : tested G P = fun _ => 0) (hl : L P = 0) : Matches r t G L P := by
  have hz : partialTest r t (fun _ => 0) = fun _ => 0 := by
    funext N
    simp only [partialTest, iteratedDeriv_fun_const_zero, Finset.sum_const_zero]
  unfold Matches
  rw [he, hz, hl, mul_zero]
  exact tendsto_const_nhds

theorem match_even (r t : ℕ) (G : ℝ → ℝ) (L : DualP) (ho : IsOddP L) (i : ℕ) :
    Matches r t G L (Polynomial.X ^ (2 * i)) := by
  apply match_trivial
  · funext x
    simp only [tested, Polynomial.eval_pow, Polynomial.eval_X, pow_mul,
      neg_sq, sub_self, mul_zero]
  · have hh := ho (Polynomial.X ^ (2 * i))
    rw [Polynomial.pow_comp, Polynomial.X_comp, pow_mul, neg_sq, ← pow_mul] at hh
    linarith only [hh]

private theorem agreement_smooth (r t : ℕ) (G : ℝ → ℝ) (h : SmoothTail r t G)
    (P : Poly) : SmoothTail r t (tested G P) := by
  intro x hx
  have hs : ContDiff ℝ (↑(r - 1 : ℕ)) (fun y : ℝ => P.eval y) := by
    simpa only [Polynomial.coe_aeval_eq_eval] using
      (P.contDiff_aeval (𝕜 := ℝ) (↑(r - 1 : ℕ)))
  have hn : ContDiffAt ℝ (↑(r - 1 : ℕ)) (fun y : ℝ => P.eval (-y)) x :=
    ContDiffAt.fun_comp (g := fun y : ℝ => P.eval y) (f := fun y : ℝ => -y)
      x hs.contDiffAt (by fun_prop)
  exact (h x hx).mul (hs.contDiffAt.sub hn)

private theorem agreement_add (r t : ℕ) (G : ℝ → ℝ) (L : DualP) (h : SmoothTail r t G)
    (P Q : Poly) (hp : Matches r t G L P) (hq : Matches r t G L Q) :
    Matches r t G L (P + Q) := by
  have he : tested G (P + Q) = fun x => tested G P x + tested G Q x := by
    funext x
    simp only [tested, Polynomial.eval_add]
    ring
  have hs : partialTest r t (tested G (P + Q)) =
      fun N => partialTest r t (tested G P) N + partialTest r t (tested G Q) N := by
    funext N
    unfold partialTest
    rw [he, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact iteratedDeriv_fun_add
      (agreement_smooth r t G h P _ (endpoint_gt t j))
      (agreement_smooth r t G h Q _ (endpoint_gt t j))
  unfold Matches at hp hq ⊢
  rw [hs, map_add, mul_add]
  exact hp.add hq

private theorem agreement_smul (r t : ℕ) (G : ℝ → ℝ) (L : DualP)
    (a : ℝ) (P : Poly) (hp : Matches r t G L P) : Matches r t G L (a • P) := by
  have he : tested G (a • P) = fun x => a * tested G P x := by
    funext x
    simp only [tested, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  have hs : partialTest r t (tested G (a • P)) =
      fun N => a * partialTest r t (tested G P) N := by
    funext N
    rw [he]
    simp only [partialTest, iteratedDeriv_const_mul_field, Finset.mul_sum]
  unfold Matches at hp ⊢
  rw [hs, map_smul, smul_eq_mul, mul_left_comm _ a]
  exact hp.const_mul a

/-- Agreement is stable under every finite linear combination of matching tests. -/
def agreement (r t : ℕ) (G : ℝ → ℝ) (L : DualP) (h : SmoothTail r t G) :
    Submodule ℝ Poly where
  carrier := {P | Matches r t G L P}
  zero_mem' := by
    apply match_trivial r t G L 0
    · funext x
      simp only [tested, Polynomial.eval_zero, sub_self, mul_zero]
    · exact map_zero L
  add_mem' := by
    intro P Q hp hq
    exact agreement_add r t G L h P Q hp hq
  smul_mem' := by
    intro a P hp
    exact agreement_smul r t G L a P hp

end UniformOddZeta
