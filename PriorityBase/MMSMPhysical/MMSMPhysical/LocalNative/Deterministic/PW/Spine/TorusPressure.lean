import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusEval
import Mathlib.Analysis.Normed.Operator.Mul

/-!
P10. Continuous polarization of the native torus pressure on the lifted chart.
The absolute estimate is in the norm of the space of bilinear maps. The two
factors are translated before convolution. This gives the output character
at k without needing to differentiate a Fourier series in physical variables.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 100000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore
variable {d : ℕ}

namespace TorusPolarization
open AttackOnStokes.Bridges.D2_TORUS TorusEvaluation

/- The window bundles the normed-space instances on the same lattice carrier. -/
abbrev PairC (d : ℕ) := (lattice d).window.X →L[ℝ] (lattice d).window.X →L[ℝ] ℂ

def pressureMultiplier (k : Mode d) (i j : Fin d) : ℂ :=
  (k i : ℂ) * (k j : ℂ) / ((latticeSq k : ℝ) : ℂ)

/-- The zero frequency follows the native division convention. -/
theorem multiplier_bound (k : Mode d) (i j : Fin d) :
    ‖pressureMultiplier k i j‖ ≤ 1 := by
  have hn : 0 ≤ latticeSq k := Finset.sum_nonneg fun l _ => sq_nonneg (k l)
  have hr : 0 ≤ (latticeSq k : ℝ) := by exact_mod_cast hn
  by_cases hz : (latticeSq k : ℝ) = 0
  · simp [pressureMultiplier,hz]
  have hp := lt_of_le_of_ne hr (Ne.symm hz)
  have hb (l : Fin d) : |(k l : ℝ)| ^ 2 ≤ (latticeSq k : ℝ) := by
    have hs : (k l) ^ 2 ≤ latticeSq k :=
      Finset.single_le_sum (fun r _ => sq_nonneg (k r)) (Finset.mem_univ l)
    rw [sq_abs]
    exact_mod_cast hs
  rw [pressureMultiplier,norm_div,norm_mul,Complex.norm_intCast,Complex.norm_intCast,
    Complex.norm_real,Real.norm_of_nonneg hr,div_le_one hp]
  nlinarith only [hb i,hb j,sq_nonneg (|(k i : ℝ)| - |(k j : ℝ)|)]

def atom (i j : Fin d) (k p : Mode d) : PairC d :=
  pressureMultiplier k i j •
    ((ContinuousLinearMap.mul ℝ ℂ).bilinearComp (component p i) (component (k-p) j))

theorem atom_apply (i j : Fin d) (k p : Mode d) (v w : (lattice d).X) :
    atom i j k p v w =
      pressureMultiplier k i j * (component p i v * component (k-p) j w) := rfl

theorem atom_bound (i j : Fin d) (k p : Mode d) :
    ‖atom i j k p‖ ≤ ‖component p i‖ * ‖component (k-p) j‖ := by
  refine (atom i j k p).opNorm_le_bound₂
    (mul_nonneg (component p i).opNorm_nonneg (component (k-p) j).opNorm_nonneg) ?_
  intro v w
  rw [atom_apply,norm_mul,norm_mul]
  calc
    _ ≤ ‖component p i v‖ * ‖component (k-p) j w‖ :=
      mul_le_of_le_one_left (by positivity) (multiplier_bound k i j)
    _ ≤ (‖component p i‖ * ‖v‖) * (‖component (k-p) j‖ * ‖w‖) :=
      mul_le_mul ((component p i).le_opNorm v) ((component (k-p) j).le_opNorm w)
        (norm_nonneg (component (k-p) j w)) (mul_nonneg (component p i).opNorm_nonneg (norm_nonneg v))
    _ = _ := by ring

/-- The bijection used in ModifiedNSE.PhysicalLimitTransport, whose
original declaration is private. -/
private def inputs (d : ℕ) : Mode d × Mode d ≃ Mode d × Mode d where
  toFun z := (z.2, z.1 - z.2)
  invFun z := (z.2 + z.1, z.1)
  left_inv := by intro z; rcases z with ⟨k, p⟩; simp
  right_inv := by intro z; rcases z with ⟨p, q⟩; simp

theorem atom_summable (i j : Fin d) :
    Summable (fun z : Mode d × Mode d => atom i j z.1 z.2) := by
  let F (z : Mode d × Mode d) := ‖component z.1 i‖ * ‖component z.2 j‖
  have hF : Summable F := summable_mul_of_summable_norm
    (f := fun p => ‖component p i‖) (g := fun q => ‖component q j‖)
    (majorant i).norm (majorant j).norm
  have h := hF.comp_injective (inputs d).injective
  refine Summable.of_norm_bounded (f := fun z : Mode d × Mode d => atom i j z.1 z.2) h ?_
  intro z
  exact atom_bound i j z.1 z.2

/-- A single output Fourier mode, including the native minus sign. -/
def modePair (k : Mode d) : PairC d :=
  -∑ i : Fin d, ∑ j : Fin d, ∑' p : Mode d, atom i j k p

-- Sum in an arbitrary Banach space before specializing to the nested operator space.
private theorem sum_modes {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    (A : Fin d → Fin d → Mode d → Mode d → E)
    (hA : ∀ i j, Summable (fun z : Mode d × Mode d => A i j z.1 z.2)) :
    Summable (fun k : Mode d => -∑ i : Fin d, ∑ j : Fin d, ∑' p : Mode d, A i j k p) := by
  have row (i j : Fin d) : Summable (fun k : Mode d => ∑' p : Mode d, A i j k p) :=
    (hA i j).prod
  have rows (i : Fin d) : Summable (fun k : Mode d =>
      ∑ j : Fin d, ∑' p : Mode d, A i j k p) :=
    summable_sum (s := Finset.univ) (f := fun j k => ∑' p, A i j k p) (fun j _ => row i j)
  have h : Summable (fun k : Mode d =>
      ∑ i : Fin d, ∑ j : Fin d, ∑' p : Mode d, A i j k p) :=
    summable_sum (s := Finset.univ) (f := fun i k => ∑ j, ∑' p, A i j k p) (fun i _ => rows i)
  exact h.neg

theorem mode_summable (d : ℕ) : Summable (fun k : Mode d => modePair k) :=
  sum_modes (d := d) (E := PairC d) atom atom_summable

private theorem map_mode {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : Fin d → Fin d → Mode d → Mode d → E)
    (hA : ∀ i j, Summable (fun z : Mode d × Mode d => A i j z.1 z.2))
    (L : E →L[ℝ] ℂ) (k : Mode d) :
    L (-∑ i : Fin d, ∑ j : Fin d, ∑' p : Mode d, A i j k p) =
      -∑ i : Fin d, ∑ j : Fin d, ∑' p : Mode d, L (A i j k p) := by
  rw [map_neg L, map_sum L]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum L]
  apply Finset.sum_congr rfl
  intro j _
  have hs : Summable (fun p : Mode d => A i j k p) := (hA i j).prod_factor k
  exact L.map_tsum hs

def evaluate (x y : (lattice d).X) : PairC d →L[ℝ] ℂ :=
  (ContinuousLinearMap.apply ℝ ℂ (show (lattice d).window.X from y)).comp
    (ContinuousLinearMap.apply ℝ ((lattice d).window.X →L[ℝ] ℂ)
      (show (lattice d).window.X from x))

/-- Use the native D2 reconstruction *before* applying the product theorem.
In particular, no generic Fourier uniqueness hypothesis is needed. -/
theorem product_modes {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore)
    (i j : Fin d) (k : Mode d) :
    UnitAddTorus.mFourierCoeff (fun x =>
      ((torusVelocity z x i * torusVelocity z x j : ℝ) : ℂ)) k =
    ∑' p : Mode d, coefficients (lattice d) z p i * coefficients (lattice d) z (k-p) j := by
  let u := torusVelocity z
  have ha : Periodic.Admissible u := (torusTransform d z hz).1
  have he : Physical.coeff u = fun l r => coefficients (lattice d) z l r :=
    reconstructed_coeff (TorusOrders.constraint hz)
  have hc : Summable (fun p => ‖Physical.coeff u p i‖) := by
    rw [he]
    simpa [Primes.weight] using TorusOrders.moments hz 0 i
  have hm : (fun x => ((u x i * u x j : ℝ) : ℂ)) =
      ⇑(componentMap ha i * componentMap ha j) := by
    funext x
    exact Complex.ofReal_mul _ _
  change UnitAddTorus.mFourierCoeff (fun x => ((u x i * u x j : ℝ) : ℂ)) k = _
  rw [hm,← componentWave ha i,product_coefficient hc]
  change (∑' p : Mode d, Physical.coeff u p i * Physical.coeff u (k-p) j) = _
  rw [he]

private theorem eval_mode (y : (lattice d).X) (k : Mode d) :
    evaluate y y (modePair k) =
      -∑ i : Fin d, ∑ j : Fin d, ∑' p : Mode d, evaluate y y (atom i j k p) :=
  map_mode (d := d) (E := PairC d) atom atom_summable (evaluate y y) k

theorem mode_spec (hd : 2 ≤ d) {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore)
    (x : Periodic.Space d) (k : Mode d) :
    let y := Translation.op (TP d hd) (fun j => x j) ((lattice d).higher (d+1) z)
    evaluate y y (modePair k) =
      UnitAddTorus.mFourier k (Periodic.quotientPoint x) *
        (-∑ i : Fin d, ∑ j : Fin d,
          pressureMultiplier k i j * UnitAddTorus.mFourierCoeff (fun t =>
            ((torusVelocity z t i * torusVelocity z t j : ℝ) : ℂ)) k) := by
  intro y
  rw [eval_mode y k, mul_neg, Finset.mul_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [product_modes hz i j k, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro p
  change atom i j k p
    (Translation.op (TP d hd) (fun r => x r) ((lattice d).higher (d+1) z))
    (Translation.op (TP d hd) (fun r => x r) ((lattice d).higher (d+1) z)) = _
  rw [atom_apply,component_spec hd hz x p i,component_spec hd hz x (k-p) j]
  have hχ : UnitAddTorus.mFourier p (Periodic.quotientPoint x) *
      UnitAddTorus.mFourier (k-p) (Periodic.quotientPoint x) =
        UnitAddTorus.mFourier k (Periodic.quotientPoint x) := by
    rw [← UnitAddTorus.mFourier_add, show p + (k-p) = k by abel]
  rw [← hχ]
  ring

end TorusPolarization

open TorusPolarization

def torusPair (d : ℕ) : (lattice d).X →L[ℝ] (lattice d).X →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (lattice d).X ℂ ℝ Complex.reCLM).comp
    (∑' k : Mode d, modePair k)

theorem torusPair_spec (hd : 2 ≤ d) {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore)
    (x : Periodic.Space d) :
    let y := Translation.op (TP d hd) (fun j => x j) ((lattice d).higher (d+1) z)
    torusPair d y y = torusPressure (torusVelocity z) (Periodic.quotientPoint x) := by
  intro y
  change (evaluate y y (∑' k : Mode d, modePair k)).re = _
  rw [(evaluate y y).map_tsum (mode_summable d),torusPressure,PhysicalFourierSynthesis.scalar]
  apply congrArg Complex.re
  apply tsum_congr
  intro k
  exact mode_spec hd hz x k

end MMSMPhysical.LocalNative.Deterministic.PW
end
