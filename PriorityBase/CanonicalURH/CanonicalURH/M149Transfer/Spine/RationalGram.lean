import CanonicalURH.M149Transfer.Spine.RationalPair

/-! The single-level operator over pairs of rationals. The complex embedding
intertwines the two operators, so the finite rational map is injective.
Surjectivity over ℚ gives the exact solve, even at equality in (176). -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer.Rational176
open scoped ComplexConjugate

variable {L : ℕ} (T : Rounded L)

def integratedQ (k : ℕ) (t : Fin 80) (n : Mode k) (i : Fin (L+1)) : Pair :=
  ∑ v : Fin 112, ∑ p : Mode k, cellMoment p.val •
    (T.data k true v t p n i - T.data k false v t p n i)

def legQ (k : ℕ) (t : Fin 80) (r : Mode k) (i : Fin (L+1)) : Pair :=
  ∑ n : Mode k, legWeight n.val r.val • integratedQ T k t n i

def modeQ (k : ℕ) (u : Gaussian176 L) (t : Fin 80) (r : Mode k) : Pair :=
  ∑ i, times (u i) (legQ T k t r i)

def penaltyQ (L : ℕ) : ℚ := 1 / (2 * 18^(2*L))
def factorQ (k : ℕ) : ℚ := ((k : ℚ)+1)^2
def denominatorQ {n : ℕ} (r : Fin n) : ℚ := 4 * (2 * (r.val : ℚ) + 1)

def applyQ (k : ℕ) (u : Gaussian176 L) : Gaussian176 L :=
  fun i => penaltyQ L • u i + factorQ k •
    ∑ t : Fin 80, ∑ r : Mode k, (denominatorQ r)⁻¹ •
      times (bar (legQ T k t r i)) (modeQ T k u t r)

theorem integrated_embed (k : ℕ) (t : Fin 80) (n : Mode k) (i : Fin (L+1)) :
    gauss (integratedQ T k t n i) = T.integrated k t n i := by
  simp only [integratedQ,gauss_sum,gauss_smul,gauss_sub,Rounded.integrated]

theorem leg_embed (k : ℕ) (t : Fin 80) (r : Mode k) (i : Fin (L+1)) :
    gauss (legQ T k t r i) = T.toBlocks.leg k t r i := by
  simp only [legQ,gauss_sum,gauss_smul,integrated_embed,Rounded.toBlocks]

theorem mode_embed (k : ℕ) (u : Gaussian176 L) (t : Fin 80) (r : Mode k) :
    gauss (modeQ T k u t r) = T.toBlocks.mode176 k (gaussian176 u) t r := by
  simp only [modeQ,gauss_sum,gauss_times,leg_embed,Blocks.mode176,gaussian_apply]

theorem penalty_cast (L : ℕ) : (penaltyQ L : ℂ) = (penalty176 L : ℂ) := by
  unfold penaltyQ penalty176
  push_cast <;> rfl

theorem factor_cast (k : ℕ) : (factorQ k : ℂ) = (factor176 k : ℂ) := by
  unfold factorQ factor176
  push_cast <;> rfl

theorem denominator_cast {n : ℕ} (r : Fin n) :
    (denominatorQ r : ℂ) = (Blocks.den176 r : ℂ) := by
  unfold denominatorQ Blocks.den176
  push_cast <;> rfl

theorem apply_embed (k : ℕ) (u : Gaussian176 L) :
    gaussian176 (applyQ T k u) = T.toBlocks.operator176 k (gaussian176 u) := by
  funext i
  change gauss (applyQ T k u i) =
    (penalty176 L : ℂ) * gauss (u i) + (factor176 k : ℂ) *
      ∑ t : Fin 80, ∑ r : Mode k, conj (T.toBlocks.leg k t r i) *
        T.toBlocks.mode176 k (gaussian176 u) t r / (Blocks.den176 r : ℂ)
  simp only [applyQ,gauss_add,gauss_smul,gauss_sum,gauss_times,gauss_bar,
    leg_embed,mode_embed,penalty_cast,factor_cast,Rat.cast_inv,denominator_cast]
  apply congrArg (fun x : ℂ => (penalty176 L : ℂ) * gauss (u i) + (factor176 k : ℂ) * x)
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro r _
  rw [div_eq_mul_inv] <;> ring

/-- View the explicitly computed operation as a rational linear map. -/
def linearQ (k : ℕ) : Gaussian176 L →ₗ[ℚ] Gaussian176 L where
  toFun := applyQ T k
  map_add' u v := by
    apply gaussian_inj
    rw [apply_embed,gaussian_add,gaussian_add,apply_embed,apply_embed,map_add]
  map_smul' c u := by
    change applyQ T k (c • u) = c • applyQ T k u
    apply gaussian_inj
    rw [apply_embed,gaussian_smul,gaussian_smul,apply_embed,map_smul]

theorem linearQ_injective (k : ℕ) : Function.Injective (linearQ T k) := by
  intro u v he
  change applyQ T k u = applyQ T k v at he
  apply gaussian_inj
  apply T.toBlocks.operator176_injective k
  rw [← apply_embed,← apply_embed,he]

/-- Existence and uniqueness are over rational pairs, without approximation. -/
theorem solveQ_unique (k : ℕ) (b : Gaussian176 L) :
    ∃! u, applyQ T k u = b := by
  have hs : Function.Surjective (linearQ T k) :=
    LinearMap.injective_iff_surjective.mp (linearQ_injective T k)
  obtain ⟨u,hu⟩ := hs b
  refine ⟨u,hu,?_⟩
  intro v hv
  exact linearQ_injective T k (show linearQ T k v = linearQ T k u from hv.trans hu.symm)

theorem solveQ_embed (k : ℕ) (a : Pair) (u : Gaussian176 L)
    (hu : applyQ T k u = column L a) :
    gaussian176 u = T.toBlocks.solve176 k (gauss a) := by
  apply T.toBlocks.operator176_injective k
  rw [← apply_embed,hu,gaussian_column,T.toBlocks.apply_solve176]

end UniversalRHTransfer.Rational176
end
