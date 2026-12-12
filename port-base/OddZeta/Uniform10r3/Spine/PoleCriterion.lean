import OddZeta.Uniform10r3.Spine.HighLimit
import OddZeta.Uniform10r3.Spine.EnergyLimit
import OddZeta.Uniform10r3.Spine.InnerCleared
import OddZeta.Uniform10r3.Spine.Valuations

/-! A finite prime estimate for the explicit, cleared matrix. -/
noncomputable section
namespace UniformOddZeta.Distance
open Filter Topology

def localFloor (r t : ℕ) : ℝ :=
  -((size r t:ℝ) / ((r:ℝ)*M t)) * (Chebyshev.psi (poleEnd t)/(M t:ℝ)) -
    fullEnergy t (ratio r) / (8 * (M t:ℝ)^2) + highSum t (ratio r) / (M t:ℝ)^2

theorem floor_limit (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    Tendsto (fun t => localFloor r t + 2 * C (ratio r)^2 * Real.log (M t))
      atTop (𝓝 (arithmeticRate (ratio r) 0)) := by
  have hh := ((((size_ratio_tendsto r hr h3).neg).mul psi_pole_limit).sub
    (energy_limit (ratio r))).add (high_limit (ratio r))
  have he : arithmeticRate (ratio r) 0 =
      -C (ratio r)*d - distanceCost (ratio r) +
        (-((2*ratio r-2)^2*(1-d)^2 + (2*ratio r-1)^2*(2*d-1))/16 +
          classSaving (ratio r)) := by
    rw [direct_rate]
    ring
  rw [he]
  apply hh.congr'
  refine Eventually.of_forall fun t => ?_
  unfold localFloor
  ring

def LocalEstimate (r t : ℕ) (q : ℚ) : Prop :=
  ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ q.den.primeFactors ⊆ S ∧
    localFloor r t - 1 / 4000 ≤
      (∑ p ∈ S, (padicValRat p q:ℝ) * Real.log (p:ℝ)) / ((r:ℝ)*M t)^2

theorem eventual_certificate (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    ∀ᶠ t : ℕ in atTop, ∀ q : ℚ, LocalEstimate r t q → PrimeCertificate r t 0 q := by
  have hs : arithmeticRate (ratio r) 0 - 1 / 4000 < arithmeticRate (ratio r) 0 := by
    linarith
  filter_upwards [(floor_limit r hr h3).eventually (lt_mem_nhds hs)] with t ht
  change arithmeticRate (ratio r) 0 - 1 / 4000 <
    localFloor r t + 2 * C (ratio r)^2 * Real.log (M t) at ht
  rintro q ⟨S,hp,hd,hq⟩
  refine ⟨S,fun p => (padicValRat p q:ℝ),hp,hd,fun _ _ => le_rfl,?_⟩
  linarith only [ht,hq]

/-- Remaining arithmetic task on a fully specified rational determinant. -/
def PoleEstimates (r : ℕ) : Prop :=
  ∀ Q : ℕ, 0 < Q → ∀ z : ℕ → ℤ, ClearedData r Q z →
    ∀ᶠ t : ℕ in atTop, ∀ I J : Pick r t,
      (poleMatrix r t Q z I J).det ≠ 0 →
      LocalEstimate r t (poleMatrix r t Q z I J).det

theorem pole_certificates (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (h : PoleEstimates r) :
    ∀ Q : ℕ, ClearsWindow r Q →
      ∃ g : ℝ, ∀ᶠ t : ℕ in atTop, ∀ I J : Pick r t,
        ∀ a : ℚ, (a : ℝ) = delta r t I J → a ≠ 0 →
          PrimeCertificate r t g ((Q : ℚ) ^ size r t * a) := by
  intro Q hQ
  obtain ⟨z,hz⟩ := cleared_data hQ
  refine ⟨0, ?_⟩
  filter_upwards [h Q hQ.1 z hz, eventual_certificate r hr h3] with t ht hc
  intro I J a ha hn
  have hh : (poleMatrix r t Q z I J).det = (Q:ℚ) ^ size r t * a := by
    apply Rat.cast_injective (α := ℝ)
    rw [pole_det r t Q z I J hr h3 hz, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, ha]
  have hq : (Q:ℚ) ≠ 0 := by exact_mod_cast hQ.1.ne'
  rw [← hh]
  exact hc _ (ht I J (by rw [hh]; exact mul_ne_zero (pow_ne_zero _ hq) hn))

#print axioms UniformOddZeta.Distance.floor_limit
#print axioms UniformOddZeta.Distance.pole_certificates
end UniformOddZeta.Distance
