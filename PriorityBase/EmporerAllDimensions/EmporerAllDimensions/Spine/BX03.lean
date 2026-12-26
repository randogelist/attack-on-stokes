import EmporerAllDimensions.Spine.Core
import Spine.Bridges.D2_TORUS

/-! Periodic Emporer in finite dimension. The prime group, the two spaces,
and their topologies are the ones used by the native periodic bridge. -/

noncomputable section
namespace EmporerAllDimensions.BX03

open AttackOnStokes.Bridges.D2_TORUS
open Filter MeasureTheory ModifiedNSE UnitAddTorus
open scoped BigOperators Topology

variable {d : ℕ} (P : Primes d)

abbrev CubePoint (d : ℕ) := Fin d → ℝ

def cube (d : ℕ) := Set.Icc (0 : CubePoint d) (fun _ => (1 : ℝ))

def torusPoint (x : CubePoint d) : Torus d := fun j => (x j : UnitAddCircle)

def character (k : Frequency d) (x : CubePoint d) : ℂ :=
  Complex.exp (∑ j, 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (x j : ℂ))

theorem character_eq (k : Frequency d) (x : CubePoint d) :
    character k x = mFourier k (torusPoint x) := by
  change Complex.exp (∑ j, 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (x j : ℂ)) =
    ∏ j : Fin d, fourier (k j) (x j : UnitAddCircle)
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum]

def cubeCoefficient (u : Physical.Field d) (g : P.Index) (i : Fin d) : ℂ :=
  ∫ x in cube d, character (-(P.valuation g)) x * (u (torusPoint x) i : ℂ)

/-- Convert normalized Haar analysis to the closed unit cube, including its boundary. -/
theorem cubeCoefficient_eq (u : Physical.Field d) (g : P.Index) (i : Fin d) :
    cubeCoefficient P u g i = Physical.coeff u (P.valuation g) i := by
  symm
  change mFourierCoeff (fun x : Torus d => (u x i : ℂ)) (P.valuation g) = _
  rw [mFourierCoeff_eq_integral _ (P.valuation g) (0 : CubePoint d)]
  have hset : {x : CubePoint d | ∀ j, x j ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin d => Set.Ioc (0 : ℝ) 1) := by ext x; simp
  simp only [Pi.zero_apply, zero_add, hset, smul_eq_mul]
  let H : CubePoint d → ℂ := fun x =>
    mFourier (-(P.valuation g)) (torusPoint x) * (u (torusPoint x) i : ℂ)
  have hAE : (Set.univ.pi (fun _ : Fin d => Set.Ioc (0 : ℝ) 1))
      =ᵐ[(volume : Measure (CubePoint d))] cube d := by
    change (Set.univ.pi (fun _ : Fin d => Set.Ioc (0 : ℝ) 1)) =ᵐ[Measure.pi
      (fun _ : Fin d => (volume : Measure ℝ))]
        Set.Icc (fun _ : Fin d => (0 : ℝ)) (fun _ => (1 : ℝ))
    exact Measure.univ_pi_Ioc_ae_eq_Icc
      (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := fun _ : Fin d => (0 : ℝ)) (g := fun _ => (1 : ℝ))
  change (∫ x in Set.univ.pi (fun _ : Fin d => Set.Ioc (0 : ℝ) 1), H x) = _
  calc
    _ = ∫ x in cube d, H x := setIntegral_congr_set (f := H) hAE
    _ = _ := by simp only [cubeCoefficient, H, character_eq]

theorem analysis (u : physicalSpace d) (g : P.Index) (i : Fin d) :
    (fourierLinearEquiv P u).val g i = cubeCoefficient P u.val g i :=
  (cubeCoefficient_eq P u.val g i).symm

/-- No constraint proof on the input array is required to state this equivalence. -/
theorem raw_range (b : P.Arithmetic) :
    P.PrimeConstraint b ↔
      ∃! u : physicalSpace d, ∀ g i, cubeCoefficient P u.val g i = b g i := by
  constructor
  · intro hb
    let c : constrainedSpace P := ⟨b, (mem_constrainedSpace P).mpr hb⟩
    refine ⟨(fourierLinearEquiv P).symm c, ?_, ?_⟩
    · intro g i
      rw [← analysis P ((fourierLinearEquiv P).symm c) g i,
        (fourierLinearEquiv P).apply_symm_apply]
    · intro u hu
      apply (fourierLinearEquiv P).injective
      rw [(fourierLinearEquiv P).apply_symm_apply]
      apply Subtype.ext
      exact funext fun g => funext fun i => (analysis P u g i).trans (hu g i)
  · rintro ⟨u, hu, _⟩
    have he : (fourierLinearEquiv P u).val = b :=
      funext fun g => funext fun i => (analysis P u g i).trans (hu g i)
    rw [← he]
    exact (mem_constrainedSpace P).mp (fourierLinearEquiv P u).property

/-- Unconditional componentwise synthesis on the torus, with a complex equality. -/
theorem synthesis (b : constrainedSpace P) (x : Torus d) (i : Fin d) :
    HasSum (fun g : P.Index => b.val g i * mFourier (P.valuation g) x)
      ((((fourierLinearEquiv P).symm b).val x i : ℝ) : ℂ) := by
  let u := (fourierLinearEquiv P).symm b
  have hb (k : Frequency d) : b.val (P.index k) i = Physical.coeff u.val k i := by
    have he := congrArg (fun c : constrainedSpace P => c.val (P.index k) i)
      ((fourierLinearEquiv P).apply_symm_apply b)
    change Physical.coeff u.val (P.valuation (P.index k)) i = b.val (P.index k) i at he
    rw [P.valuation_index] at he
    exact he.symm
  have hs : Summable (fun k : Frequency d => ‖Physical.coeff u.val k i‖) := by
    simpa [Primes.weight] using (physical_constrained u.property).1 0 i
  have ht : Summable (fun k : Frequency d => mFourier k x * Physical.coeff u.val k i) := by
    apply Summable.of_norm_bounded hs
    intro k
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ((mFourier k).norm_coe_le_norm x)
      (norm_nonneg _)).trans (by simp [mFourier_norm])
  have hr : HasSum (fun k : Frequency d => mFourier k x * Physical.coeff u.val k i)
      ((u.val x i : ℝ) : ℂ) := by
    rw [← PhysicalFourierSynthesis.scalar_coeff u.val u.property i x]
    exact ht.hasSum
  apply P.index.hasSum_iff.mp
  apply hr.congr_fun
  intro k
  simp only [Function.comp_apply, P.valuation_index, hb, mul_comm]

theorem synthesis_lift (b : constrainedSpace P) (x : CubePoint d) (i : Fin d) :
    HasSum (fun g : P.Index => b.val g i * character (P.valuation g) x)
      ((((fourierLinearEquiv P).symm b).val (torusPoint x) i : ℝ) : ℂ) := by
  simpa only [character_eq] using synthesis P b (torusPoint x) i

/-- Detect arbitrary filter limits using the component moments of differences. -/
theorem tendsto_iff_moments {ι : Type*} (l : Filter ι)
    (f : ι → constrainedSpace P) (b : constrainedSpace P) :
    letI : TopologicalSpace (constrainedSpace P) := primeTopology P
    Tendsto f l (𝓝 b) ↔ ∀ m i,
      Tendsto (fun x => P.primeMoment m i (f x - b).val) l (𝓝 0) := by
  letI : TopologicalSpace (constrainedSpace P) := primeTopology P
  change Tendsto f l (𝓝 b) ↔ ∀ m i,
    Tendsto (fun x => P.primeMoment m i (f x - b).val) l (𝓝 0)
  have hi : Topology.IsInducing (momentLevel P) := ⟨rfl⟩
  rw [hi.tendsto_nhds_iff, tendsto_pi_nhds]
  apply forall_congr'
  intro m
  rw [tendsto_pi_nhds]
  apply forall_congr'
  intro i
  change Tendsto (fun x => momentLevel P (f x) m i) l (𝓝 (momentLevel P b m i)) ↔ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← momentLevel_sub, norm_momentLevel]

/-! Literal Euclidean moments. Using the square root of the sum of squares
avoids accidentally taking the maximum norm of a function type. -/

def length₂ (z : Fin d → ℝ) : ℝ := Real.sqrt (∑ j, z j ^ 2)

private theorem component_le_length (z : Fin d → ℝ) (hz : ∀ j, 0 ≤ z j)
    (i : Fin d) : z i ≤ length₂ z := by
  have hn : 0 ≤ length₂ z := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (hz i) hn).mp
  unfold length₂
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (z j)))]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)

private theorem length_le_sum (z : Fin d → ℝ) (hz : ∀ j, 0 ≤ z j) :
    length₂ z ≤ ∑ j, z j := by
  have hn : 0 ≤ length₂ z := Real.sqrt_nonneg _
  apply (sq_le_sq₀ hn (Finset.sum_nonneg (s := Finset.univ) (fun j _ => hz j))).mp
  unfold length₂
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (z j))),
    sq (∑ j, z j), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ => hz i) (Finset.mem_univ j)) (hz j)

def radialWeight (m : ℕ) (k : Frequency d) : ℝ :=
  (1 + length₂ (fun j => |(k j : ℝ)|)) ^ m

def mass (m : ℕ) (b : P.Arithmetic) (g : P.Index) : ℝ :=
  radialWeight m (P.valuation g) * length₂ (fun i => ‖b g i‖)

def euclideanMoment (m : ℕ) (b : P.Arithmetic) : ℝ := ∑' g, mass P m b g

def Admissible (b : P.Arithmetic) : Prop :=
  (∀ m : ℕ, Summable (mass P m b)) ∧ (∀ i, b 1 i = 0) ∧
  (∀ g i, b (g⁻¹) i = star (b g i)) ∧ ∀ g, ∑ i, (P.valuation g i : ℂ) * b g i = 0

private theorem mass_nonneg (m : ℕ) (b : P.Arithmetic) (g : P.Index) :
    0 ≤ mass P m b g := by
  unfold mass radialWeight length₂
  positivity

private theorem mass_le_components (m : ℕ) (b : P.Arithmetic) (g : P.Index) :
    mass P m b g ≤ ∑ i, Primes.weight m (P.valuation g) * ‖b g i‖ := by
  rw [← Finset.mul_sum]
  unfold mass radialWeight Primes.weight
  exact mul_le_mul
    (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _))
      (add_le_add le_rfl (length_le_sum _ (fun j => abs_nonneg (P.valuation g j : ℝ)))) m)
    (length_le_sum _ (fun i => norm_nonneg (b g i))) (Real.sqrt_nonneg _)
    (by positivity)

private theorem component_le_mass (m : ℕ) (b : P.Arithmetic) (i : Fin d) (g : P.Index) :
    Primes.weight m (P.valuation g) * ‖b g i‖ ≤ (1 + (d : ℝ)) ^ m * mass P m b g := by
  let z : Fin d → ℝ := fun j => |(P.valuation g j : ℝ)|
  have hz (j : Fin d) : 0 ≤ z j := abs_nonneg _
  have hsum : ∑ j, z j ≤ (d : ℝ) * length₂ z := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => component_le_length z hz j)
  have hw : 1 + ∑ j, z j ≤ (1 + (d : ℝ)) * (1 + length₂ z) := by
    have hn : 0 ≤ length₂ z := Real.sqrt_nonneg _
    linarith [Nat.cast_nonneg (α := ℝ) d]
  unfold mass radialWeight Primes.weight
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀
    (add_nonneg zero_le_one (Finset.sum_nonneg (fun j _ => hz j))) hw m)
    (component_le_length _ (fun j => norm_nonneg (b g j)) i) (norm_nonneg _)
    (pow_nonneg (mul_nonneg (show 0 ≤ 1 + (d : ℝ) by positivity)
      (add_nonneg zero_le_one (Real.sqrt_nonneg _))) m)

private theorem components_hasSum (m : ℕ) (b : P.Arithmetic) (hb : P.PrimeConstraint b) :
    HasSum (fun g => ∑ i, Primes.weight m (P.valuation g) * ‖b g i‖)
      (∑ i, P.primeMoment m i b) :=
  hasSum_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => (hb.1 m i).hasSum)

theorem admissible_iff (b : P.Arithmetic) : Admissible P b ↔ P.PrimeConstraint b := by
  constructor
  · intro hb
    refine ⟨?_, hb.2⟩
    intro m i
    exact Summable.of_nonneg_of_le (fun g => by unfold Primes.weight; positivity)
      (component_le_mass P m b i) ((hb.1 m).mul_left ((1 + (d : ℝ)) ^ m))
  · intro hb
    exact ⟨fun m => Summable.of_nonneg_of_le (mass_nonneg P m b)
      (mass_le_components P m b) (components_hasSum P m b hb).summable, hb.2⟩

theorem euclidean_raw_range (b : P.Arithmetic) :
    Admissible P b ↔
      ∃! u : physicalSpace d, ∀ g i, cubeCoefficient P u.val g i = b g i :=
  (admissible_iff P b).trans (raw_range P b)

theorem moment_bounds (b : constrainedSpace P) (m : ℕ) :
    euclideanMoment P m b.val ≤ ∑ i, P.primeMoment m i b.val ∧
    ∀ i, P.primeMoment m i b.val ≤ (1 + (d : ℝ)) ^ m * euclideanMoment P m b.val := by
  have hb := (mem_constrainedSpace P).mp b.property
  have he := ((admissible_iff P b.val).mpr hb).1 m
  have hs := components_hasSum P m b.val hb
  refine ⟨(he.tsum_le_tsum (mass_le_components P m b.val) hs.summable).trans_eq hs.tsum_eq, ?_⟩
  intro i
  exact ((hb.1 m i).tsum_le_tsum (component_le_mass P m b.val i)
    (he.mul_left ((1 + (d : ℝ)) ^ m))).trans_eq tsum_mul_left

theorem tendsto_iff_euclidean {ι : Type*} (l : Filter ι)
    (f : ι → constrainedSpace P) (b : constrainedSpace P) :
    letI : TopologicalSpace (constrainedSpace P) := primeTopology P
    Tendsto f l (𝓝 b) ↔ ∀ m,
      Tendsto (fun x => euclideanMoment P m (f x - b).val) l (𝓝 0) := by
  letI : TopologicalSpace (constrainedSpace P) := primeTopology P
  change Tendsto f l (𝓝 b) ↔ ∀ m,
    Tendsto (fun x => euclideanMoment P m (f x - b).val) l (𝓝 0)
  rw [tendsto_iff_moments P l f b]
  constructor
  · intro h m
    apply squeeze_zero (fun x => tsum_nonneg (mass_nonneg P m (f x - b).val))
      (fun x => (moment_bounds P (f x - b) m).1)
    have ht := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => h m i)
    simpa only [Finset.sum_const_zero] using ht
  · intro h m i
    apply squeeze_zero (fun x => (norm_nonneg (momentLevel P (f x - b) m i)).trans_eq
      (norm_momentLevel P (f x - b) m i)) (fun x => (moment_bounds P (f x - b) m).2 i)
    simpa only [mul_zero] using (h m).const_mul ((1 + (d : ℝ)) ^ m)

theorem periodic_identity :
    letI : TopologicalSpace (physicalSpace d) := physicalTopology d
    letI : TopologicalSpace (constrainedSpace P) := primeTopology P
    ∃ T : physicalSpace d ≃L[ℝ] constrainedSpace P,
      (∀ (u : physicalSpace d) g i, (T u).val g i = cubeCoefficient P u.val g i) ∧
      (∀ (b : constrainedSpace P) (x : CubePoint d) (i : Fin d),
        HasSum (fun g : P.Index => b.val g i * character (P.valuation g) x)
        (((T.symm b).val (torusPoint x) i : ℝ) : ℂ)) ∧
      (∀ b : P.Arithmetic, Admissible P b ↔
        ∃! u : physicalSpace d, ∀ g i, cubeCoefficient P u.val g i = b g i) ∧
      (∀ (u : physicalSpace d) r, physicalSobolevEnergy u r = P.primeSobolev r (T u).val) := by
  letI : TopologicalSpace (physicalSpace d) := physicalTopology d
  letI : TopologicalSpace (constrainedSpace P) := primeTopology P
  exact ⟨fourierFrechetEquiv P, analysis P, synthesis_lift P, euclidean_raw_range P,
    physical_sobolev_prime P⟩

end EmporerAllDimensions.BX03
end
