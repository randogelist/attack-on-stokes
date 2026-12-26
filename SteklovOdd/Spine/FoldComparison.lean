import Spine.FoldFacts
import Spine.ConeEndpoint

/-! Compare the eigenvalue and endpoint at two ordered scales.
The profile on the smaller interval supplies the contracting functional. -/

namespace SteklovOdd

open Set

structure FoldEigen (k : ℝ → ℝ) where
  A : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ)
  u : C(ℝ, ℝ)
  p : ℝ
  hp : 0 < p
  hu : Falling u
  hu1 : 0 < u 1
  norm : moment u u = 1
  eig : A u = p • u
  repr : RepresentsFold A k
  sym : ∀ w, moment u (A w) = p * moment u w

variable {k l : ℝ → ℝ}

theorem FoldEigen.cross_pos (U : FoldEigen k) (V : FoldEigen l) : 0 < moment U.u V.u := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h : (∫ _ in (0 : ℝ)..1, U.u 1 * V.u 1) ≤ moment U.u V.u := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (continuous_const.intervalIntegrable _ _)
      ((U.u.continuous.mul V.u.continuous).intervalIntegrable _ _) ?_
    intro x hx
    exact mul_le_mul (U.hu.2 hx h1 hx.2) (V.hu.2 hx h1 hx.2) V.hu1.le (U.hu.1 x hx)
  exact lt_of_lt_of_le (show 0 < (∫ _ in (0 : ℝ)..1, U.u 1 * V.u 1) by
    simpa using mul_pos U.hu1 V.hu1) h

theorem FoldEigen.ordered (U : FoldEigen k) (V : FoldEigen l)
    (hk : GoodFold k) (hl : GoodFold l) (hkl : ∀ s ∈ Icc (0 : ℝ) 2, l s ≤ k s) :
    V.p ≤ U.p := by
  have h : moment U.u (V.A V.u) ≤ moment U.u (U.A V.u) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((U.u.continuous.mul (V.A V.u).continuous).intervalIntegrable _ _)
      ((U.u.continuous.mul (U.A V.u).continuous).intervalIntegrable _ _) ?_
    intro x hx
    apply mul_le_mul_of_nonneg_left _ (U.hu.1 _ hx)
    rw [V.repr _ x hx, U.repr _ x hx]
    exact foldEval_mono hk.cont hl.cont hkl V.hu x hx
  rw [V.eig, map_smul, smul_eq_mul, U.sym] at h
  exact le_of_mul_le_mul_right h (U.cross_pos V)

theorem FoldEigen.endpoint (U : FoldEigen k) (V : FoldEigen l)
    (hk : GoodFold k) (hl : GoodFold l) (hkl : ∀ s ∈ Icc (0 : ℝ) 2, l s ≤ k s)
    (hgap : AntitoneOn (fun s => l s - k s) (Icc (0 : ℝ) 2)) : V.u 1 ≤ U.u 1 := by
  apply cone_endpoint_le U.hp (U.ordered V hk hl hkl) U.hu V.hu U.hu1 U.norm V.norm
    U.eig (hk.map U.repr) U.sym (hk.row U.repr)
  intro x hx y hy hxy
  have h := foldEval_antitone (k := fun s => l s - k s) (hl.cont.sub hk.cont) hgap V.hu hx hy hxy
  rw [foldEval_sub hk.cont hl.cont, foldEval_sub hk.cont hl.cont,
    ← U.repr V.u y hy, ← U.repr V.u x hx, ← V.repr V.u y hy, ← V.repr V.u x hx, V.eig] at h
  change V.p * V.u y - U.A V.u y ≤ V.p * V.u x - U.A V.u x at h
  linarith only [h]

noncomputable def FoldEigen.rate (U : FoldEigen k) : ℝ := U.p * (U.u 1) ^ 2 / 2

theorem FoldEigen.rate_le (U : FoldEigen k) (V : FoldEigen l)
    (hk : GoodFold k) (hl : GoodFold l) (hkl : ∀ s ∈ Icc (0 : ℝ) 2, l s ≤ k s)
    (hgap : AntitoneOn (fun s => l s - k s) (Icc (0 : ℝ) 2)) : V.rate ≤ U.rate :=
  div_le_div_of_nonneg_right (mul_le_mul (U.ordered V hk hl hkl)
    (pow_le_pow_left₀ V.hu1.le (U.endpoint V hk hl hkl hgap) 2)
    (sq_nonneg _) U.hp.le) (by norm_num)

end SteklovOdd
