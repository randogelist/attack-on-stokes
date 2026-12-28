import Ramanujanse.T3Liouville.main
import Ramanujanse.T3Liouville.WindowApprox.Spine.Paths

/-! The canonical Galerkin solution as a polynomial trajectory. Its normalized
amplitude uses only the initial energy, so the estimate also covers zero data. -/

noncomputable section
set_option autoImplicit false
open SingularClosure MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular

namespace T3Liouville.WA

private theorem axis_sq_le_energy {ν : ℝ} {a : Field} {N : ℕ}
    (g : GalerkinSolution ν a N) {s : ℝ} (hs : 0 ≤ s) (i : Axis) :
    readAxis (g.coeff s) i ^ 2 ≤ coefficientEnergy N (g.coeff s) := by
  by_cases hk : i.1 ∈ cutoffModes N
  · calc
      readAxis (g.coeff s) i ^ 2 ≤ Complex.normSq (g.coeff s i.1 i.2.1) := by
        rw [sq, readAxis]
        split
        · exact Complex.im_sq_le_normSq _
        · exact Complex.re_sq_le_normSq _
      _ ≤ ∑ j : Fin 3, Complex.normSq (g.coeff s i.1 j) :=
        Finset.single_le_sum (f := fun j => Complex.normSq (g.coeff s i.1 j))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i.2.1)
      _ ≤ coefficientEnergy N (g.coeff s) :=
        Finset.single_le_sum (f := fun k => ∑ j : Fin 3, Complex.normSq (g.coeff s k j))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) hk
  · have hz : readAxis (g.coeff s) i = 0 := by
      simp [readAxis, g.mode_support s hs i.1 hk i.2.1]
    rw [hz, sq, zero_mul]
    exact coefficientEnergy_nonneg _ _

/-- Every real polynomial representation of the native field and rate
admits the same path. Its fourth amplitude power is bounded by the initial
squared dissipation, providing a relative error estimate at the origin. -/
theorem orbit (ν : ℝ) (hν : 0 < ν) (n : ℕ) {R : ℝ} (hR : 1 ≤ R)
    {F : Axis → Poly Axis} {q : Poly Axis}
    (hF : ∀ x : FourierCoeff, ∀ i, (F i).eval (readAxis x) = fieldAxis ν n x i)
    (hq : ∀ x : FourierCoeff, q.eval (readAxis x) = (native ν).rate ν n x)
    (b : SmoothDatum) (hb : (native ν).ball0 n R (state ν hν b n 0)) :
    ∃ g : T3Liouville.WA.Path F q R,
      g.x = (fun t => readAxis (state ν hν b n t)) ∧
      g.cost = paid ν hν b n ∧
      g.u ^ 4 ≤ ν ^ 3 * (native ν).rate ν n (state ν hν b n 0) := by
  let E := coefficientEnergy (n + 1) (state ν hν b n 0)
  let u := Real.sqrt E / R
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hE : 0 ≤ E := coefficientEnergy_nonneg _ _
  have hu₀ : 0 ≤ u := div_nonneg (Real.sqrt_nonneg _) hRp.le
  have hu₁ : u ≤ 1 := by
    apply (div_le_iff₀ hRp).mpr
    rw [one_mul]
    exact Real.sqrt_le_iff.mpr ⟨hRp.le, hb.2⟩
  have hbound : ∀ t : ℝ, 0 ≤ t → ∀ i, |readAxis (state ν hν b n t) i| ≤ R * u := by
    intro t ht i
    have hscale : R * u = Real.sqrt E := mul_div_cancel₀ _ hRp.ne'
    rw [hscale]
    exact Real.abs_le_sqrt ((axis_sq_le_energy (canonicalFamily ν hν b n) ht i).trans
      ((canonicalFamily ν hν b n).coefficientEnergy_le_initial hν.le ht))
  have hu₄ : u ^ 4 ≤ ν ^ 3 * (native ν).rate ν n (state ν hν b n 0) := by
    rw [rate_state, mul_div_cancel₀ _ (pow_pos hν 3).ne']
    calc
      u ^ 4 ≤ Real.sqrt E ^ 4 :=
        pow_le_pow_left₀ hu₀ (div_le_self (Real.sqrt_nonneg E) hR) 4
      _ = E ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hE]
      _ ≤ canonicalD ν hν b n 0 ^ 2 :=
        pow_le_pow_left₀ hE (coefficientEnergy_le_dissipation (n + 1) (state ν hν b n 0)) 2
  let g : T3Liouville.WA.Path F q R :=
    { x := fun t => readAxis (state ν hν b n t)
      cost := paid ν hν b n
      u := u
      u0 := hu₀
      u1 := hu₁
      bound := hbound
      cx := axis_continuous ν hν b n
      dx := by
        intro t ht i
        rw [hF]
        exact axis_deriv ν hν b n t ht i
      cc := paid_continuous ν hν b n
      dc := by
        intro t ht
        rw [hq, rate_state]
        exact paid_deriv ν hν b n t ht }
  exact ⟨g, rfl, rfl, hu₄⟩

end T3Liouville.WA
end
