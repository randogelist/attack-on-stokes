import ModifiedNSE.PhysicalLimitMean
import ModifiedNSE.PhysicalFourierDerivatives
import ModifiedNSE.FourierEvolutionLimit

/-! Products of absolutely convergent Fourier series and the physical convection term. -/

set_option autoImplicit false

namespace ModifiedNSE.PhysicalLimitTransport
noncomputable section

open PhysicalFourierSynthesis
open scoped BigOperators

variable {d : ℕ}

/-- The change of variables from an output mode and its first input mode to the two inputs. -/
private def inputs (d : ℕ) : Mode d × Mode d ≃ Mode d × Mode d where
  toFun z := (z.2, z.1 - z.2)
  invFun z := (z.2 + z.1, z.1)
  left_inv := by intro z; rcases z with ⟨k, p⟩; simp
  right_inv := by intro z; rcases z with ⟨p, q⟩; simp

def convolution (b e : Mode d → ℂ) (k : Mode d) : ℂ :=
  ∑' p : Mode d, b p * e (k - p)

private theorem pairs_summable {b e : Mode d → ℂ}
    (hb : Summable (fun p => ‖b p‖)) (he : Summable (fun q => ‖e q‖)) :
    Summable (fun z : Mode d × Mode d => b z.2 * e (z.1 - z.2)) := by
  let F : Mode d × Mode d → ℂ := fun z => b z.1 * e z.2
  have hF : Summable F := summable_mul_of_summable_norm (f := b) (g := e) hb he
  change Summable (F ∘ (inputs d))
  exact ((inputs d).summable_iff (f := F)).2 hF

/-- Fourier synthesis takes the lattice convolution to pointwise multiplication. -/
theorem scalar_mul (b e : Mode d → ℂ) (hb : Summable (fun p => ‖b p‖))
    (he : Summable (fun q => ‖e q‖)) (x : Periodic.Torus d) :
    scalar b x * scalar e x = scalar (convolution b e) x := by
  let F (p : Mode d) := UnitAddTorus.mFourier p x * b p
  let G (q : Mode d) := UnitAddTorus.mFourier q x * e q
  have hF : Summable (fun p => ‖F p‖) := by
    simpa only [F, PhysicalLimitVelocity.term_norm] using hb
  have hG : Summable (fun q => ‖G q‖) := by
    simpa only [G, PhysicalLimitVelocity.term_norm] using he
  let H (z : Mode d × Mode d) := F z.1 * G z.2
  have hH : Summable H := summable_mul_of_summable_norm hF hG
  have hpair : Summable (fun z : Mode d × Mode d => H (inputs d z)) :=
    hH.comp_injective (inputs d).injective
  calc
    _ = ∑' z, H z := tsum_mul_tsum_of_summable_norm hF hG
    _ = ∑' z, H (inputs d z) := ((inputs d).tsum_eq H).symm
    _ = ∑' k : Mode d, ∑' p : Mode d, F p * G (k - p) := hpair.tsum_prod
    _ = scalar (convolution b e) x := by
      unfold scalar
      apply tsum_congr
      intro k
      unfold convolution
      rw [← tsum_mul_left]
      apply tsum_congr
      intro p
      have hc : UnitAddTorus.mFourier p x * UnitAddTorus.mFourier (k - p) x =
          UnitAddTorus.mFourier k x := by
        rw [← UnitAddTorus.mFourier_add, show p + (k - p) = k by abel]
      dsimp only [F, G]
      rw [← hc]
      ring

/-- Conjugate symmetry makes the synthesized scalar real pointwise. -/
theorem scalar_real (b : Mode d → ℂ) (hr : ∀ k, b (-k) = star (b k)) (x : Periodic.Torus d) :
    ((scalar b x).re : ℂ) = scalar b x := by
  apply Complex.conj_eq_iff_re.mp
  change star (scalar b x) = scalar b x
  unfold scalar
  rw [tsum_star]
  calc
    _ = ∑' k : Mode d, UnitAddTorus.mFourier (-k) x * b (-k) := by
      apply tsum_congr
      intro k
      rw [star_mul, UnitAddTorus.mFourier_neg, hr k]
      exact mul_comm _ _
    _ = _ := (Equiv.neg (Mode d)).tsum_eq (fun k => UnitAddTorus.mFourier k x * b k)

/-- The transport appearing in the limiting Galerkin equation synthesizes to the literal
convective product on the torus. -/
theorem convection_eq_transport (v : Coeff d)
    (hm : ∀ (i : Fin d) (m : ℕ), Summable (fun k => LatticeMoments.wienerWeight m k * ‖v k i‖))
    (hr : ∀ k i, v (-k) i = star (v k i)) (i : Fin d) (x : Periodic.Torus d) :
    (∑ j : Fin d, field v x j * Periodic.coordinateDerivative (fun y => field v y i) j x) =
      (scalar (fun k => FourierEvolutionLimit.transport v k i) x).re := by
  let b : Fin d → Mode d → ℂ := fun j k => v k j
  let e : Fin d → Mode d → ℂ := fun j q => derivativeSymbol j q * v q i
  have hb (j : Fin d) : Summable (fun p => ‖b j p‖) := by
    simpa only [b, LatticeMoments.wienerWeight, pow_zero, one_mul] using (hm j 0)
  have he (j : Fin d) : Summable (fun q => ‖e j q‖) := by
    simpa only [e, LatticeMoments.wienerWeight, pow_zero, one_mul] using
      derivative_moments (fun q => v q i) (hm i) j 0
  have hpair (j : Fin d) := pairs_summable (hb j) (he j)
  have hconv (j : Fin d) : Summable (convolution (b j) (e j)) := (hpair j).prod
  have htr (k : Mode d) : FourierEvolutionLimit.transport v k i =
      ∑ j : Fin d, convolution (b j) (e j) k := by
    calc
      _ = ∑' p : Mode d, ∑ j : Fin d, b j p * e j (k - p) := by
        unfold FourierEvolutionLimit.transport
        apply tsum_congr
        intro p
        unfold FourierEvolutionLimit.term
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        simp only [e, b, derivativeSymbol, Pi.sub_apply, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      _ = _ := Summable.tsum_finsetSum (fun j _ => (hpair j).prod_factor k)
  have hs (j : Fin d) : Summable (fun k => UnitAddTorus.mFourier k x * convolution (b j) (e j) k) := by
    apply Summable.of_norm
    simpa only [PhysicalLimitVelocity.term_norm] using (hconv j).norm
  have hscalar : (∑ j : Fin d, scalar (convolution (b j) (e j)) x) =
      scalar (fun k => FourierEvolutionLimit.transport v k i) x := by
    unfold scalar
    rw [← Summable.tsum_finsetSum (fun j _ => hs j)]
    apply tsum_congr
    intro k
    change (∑ j : Fin d, UnitAddTorus.mFourier k x * convolution (b j) (e j) k) =
      UnitAddTorus.mFourier k x * FourierEvolutionLimit.transport v k i
    rw [htr k, Finset.mul_sum]
  calc
    _ = ∑ j : Fin d, (scalar (convolution (b j) (e j)) x).re := by
      apply Finset.sum_congr rfl
      intro j _
      change (scalar (b j) x).re * Periodic.coordinateDerivative
        (fun y => (scalar (fun k => v k i) y).re) j x = _
      rw [coordinateDerivative_scalar (fun k => v k i) (hm i) j x]
      change (scalar (b j) x).re * (scalar (e j) x).re = _
      rw [← scalar_mul (b j) (e j) (hb j) (he j) x]
      calc
        _ = (((scalar (b j) x).re : ℂ) * scalar (e j) x).re :=
          (Complex.re_ofReal_mul _ _).symm
        _ = _ := by rw [scalar_real (b j) (fun k => hr k j) x]
    _ = _ := (Complex.re_sum _ _).symm.trans (congrArg Complex.re hscalar)

end
end ModifiedNSE.PhysicalLimitTransport
