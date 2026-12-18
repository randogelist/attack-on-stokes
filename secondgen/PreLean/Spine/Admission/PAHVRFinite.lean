import PreLean.Spine.Admission.PAHVRSeparation
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A uniform finite set of AHVR measurements

The kernels of successive moment prefixes stabilize in the finite coordinate
space. The resulting cutoff depends only on the chosen coordinate set. To
reconstruct arbitrary pairings, we also separate arbitrary complex vectors,
without assuming that every such vector is a polynomial gradient.
-/

noncomputable section

namespace Secondgen.Admission

private def pairing (I : Finset Index) (h : Index → ℂ) : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ i ∈ I.attach, x i * h i
  map_add' x y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

private theorem pairing_gradient (I : Finset Index) (p : Poly) (h : Index → ℂ) :
    pairing I h (fun i : I => gradient p i) = PFunctional I p h :=
  I.sum_attach (fun i => gradient p i * h i)

private def measurement (I : Finset Index) (r : ℕ) : (I → ℂ) →ₗ[ℂ] ℂ :=
  pairing I (ahvrTangent (ahvrEven (r + 1)))

private def prefixKernel (I : Finset Index) (N : ℕ) : Submodule ℂ (I → ℂ) :=
  ⨅ r : Fin N, LinearMap.ker (measurement I r)

private theorem mem_prefixKernel (I : Finset Index) (N : ℕ) (x : I → ℂ) :
    x ∈ prefixKernel I N ↔ ∀ r : ℕ, r < N → measurement I r x = 0 := by
  simp only [prefixKernel, Submodule.mem_iInf, LinearMap.mem_ker, Fin.forall_iff]

private theorem exists_stable_prefix (I : Finset Index) :
    ∃ N : ℕ, ∀ x ∈ prefixKernel I N, ∀ r : ℕ, measurement I r x = 0 := by
  obtain ⟨_, ⟨N, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal
    (Set.range (prefixKernel I)) (Set.range_nonempty _)
  refine ⟨N, ?_⟩
  intro x hx r
  let M := max N (r + 1)
  have hle : prefixKernel I M ≤ prefixKernel I N := by
    intro y hy
    exact (mem_prefixKernel I N y).mpr fun k hk =>
      (mem_prefixKernel I M y).mp hy k (hk.trans_le (le_max_left N (r + 1)))
  have heq : prefixKernel I M = prefixKernel I N := by
    by_contra hne
    exact hmin _ ⟨M, rfl⟩ (lt_of_le_of_ne hle hne)
  exact (mem_prefixKernel I M x).mp (heq.symm ▸ hx) r
    ((Nat.lt_succ_self r).trans_le (le_max_right N (r + 1)))

/-- A single prefix of positive even shifts tests vanishing for every polynomial. -/
theorem exists_ahvr_cutoff (I : Finset Index) :
    ∃ N : ℕ, ∀ p : Poly,
      (∀ r : ℕ, r < N → PFunctional I p (ahvrTangent (ahvrEven (r + 1))) = 0) ↔
      ∀ i ∈ I, gradient p i = 0 := by
  obtain ⟨N, hN⟩ := exists_stable_prefix I
  refine ⟨N, fun p => ?_⟩
  rw [← ahvr_even_vanishing_iff]
  constructor
  · intro h
    have hx : (fun i : I => gradient p i) ∈ prefixKernel I N := by
      apply (mem_prefixKernel I N _).mpr
      intro r hr
      rw [measurement, pairing_gradient]
      exact h r hr
    intro r
    simpa only [measurement, pairing_gradient] using hN _ hx r
  · exact fun h r _ => h r

private def primeWeight (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt (n + 1) : ℂ) * (GP.weight n : ℂ)

private theorem coordinate_hasSum (i : Index) (r : ℕ) :
    HasSum (fun n => primeWeight n * (GP.feature i.1 i.2 n : ℂ) * (point n : ℂ) ^ r)
      (ahvrTangent (ahvrEven r) i) := by
  simpa only [primeWeight, mangoldtBeta, beta, PFunctional, Finset.sum_singleton,
    gradient, MvPolynomial.pderiv_X_self, map_one, one_mul, Complex.ofReal_mul,
    mul_assoc] using ahvr_even_hasSum {i} (MvPolynomial.X i) r

private theorem measurement_separation (I : Finset Index) (c : Index → ℂ)
    (h : ∀ r : ℕ, measurement I r (fun i : I => c i) = 0) :
    ∀ i ∈ I, c i = 0 := by
  let b (n : ℕ) := primeWeight n * (∑ i ∈ I, c i * (GP.feature i.1 i.2 n : ℂ)) *
    (point n : ℂ)
  have hm (r : ℕ) : HasSum (fun n => b n * (point n : ℂ) ^ r) 0 := by
    rw [← h r]
    change HasSum _ (∑ i ∈ I.attach, c i * ahvrTangent (ahvrEven (r + 1)) i)
    rw [I.sum_attach (fun i => c i * ahvrTangent (ahvrEven (r + 1)) i)]
    simp only [b, Finset.mul_sum, Finset.sum_mul]
    apply hasSum_sum
    intro i _
    refine ((coordinate_hasSum i (r + 1)).mul_left (c i)).congr_fun ?_
    intro n
    rw [pow_succ']
    ac_rfl
  have hb : Summable (fun n => ‖b n‖) := by
    apply summable_norm_iff.mpr
    simpa only [pow_zero, mul_one] using (hm 0).summable
  have hz := gp_moment_unique b hb (fun r => (hm r).tsum_eq)
  have hrow (n : ℕ) (hp : Nat.Prime (n + 1)) :
      (∑ i ∈ I, c i * (GP.feature i.1 i.2 n : ℂ)) = 0 := by
    have hw : primeWeight n ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (ArithmeticFunction.vonMangoldt_ne_zero_iff.mpr
        hp.prime.isPrimePow)) (Complex.ofReal_ne_zero.mpr (GP.weight_pos n).ne')
    have ht : (point n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold point; positivity)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (hz n)).resolve_right ht)).resolve_left hw
  have hr := gp_separation_on I (fun i => (c i).re) {n | Nat.Prime n}
    Nat.infinite_setOfPred_prime (fun n hn => by
      simpa only [Complex.re_sum, Complex.re_mul_ofReal, Complex.zero_re] using
        congrArg Complex.re (hrow n hn))
  have hi := gp_separation_on I (fun i => (c i).im) {n | Nat.Prime n}
    Nat.infinite_setOfPred_prime (fun n hn => by
      simpa only [Complex.im_sum, Complex.im_mul_ofReal, Complex.zero_im] using
        congrArg Complex.im (hrow n hn))
  exact fun i hmem => Complex.ext (hr i hmem) (hi i hmem)

/-- Every direction has a fixed linear reconstruction from the finite measurements.
The coefficients may depend on the direction and the chart, but work for all polynomials. -/
theorem exists_ahvr_reconstruction (I : Finset Index) :
    ∃ N : ℕ, ∀ h : Index → ℂ, ∃ a : Fin N → ℂ, ∀ p : Poly,
      PFunctional I p h =
        ∑ r : Fin N, a r * PFunctional I p (ahvrTangent (ahvrEven (r.val + 1))) := by
  obtain ⟨N, hN⟩ := exists_stable_prefix I
  refine ⟨N, fun h => ?_⟩
  let L : Fin N → (I → ℂ) →ₗ[ℂ] ℂ := fun r => measurement I r
  have hle : (⨅ r : Fin N, LinearMap.ker (L r)) ≤ LinearMap.ker (pairing I h) := by
    intro x hx
    let c (i : Index) := if hi : i ∈ I then x ⟨i, hi⟩ else 0
    have hc : (fun i : I => c i) = x := by
      funext i
      simp [c, i.property]
    have hz := measurement_separation I c (by rw [hc]; exact hN x hx)
    have hx0 : x = 0 := by
      rw [← hc]
      funext i
      exact hz i i.property
    rw [hx0]
    exact Submodule.zero_mem _
  have hs : pairing I h ∈ Submodule.span ℂ (Set.range L) := mem_span_of_iInf_ker_le_ker hle
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hs
  refine ⟨a, fun p => ?_⟩
  have he := LinearMap.congr_fun ha (fun i : I => gradient p i)
  simpa only [L, measurement, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    pairing_gradient] using he.symm

end Secondgen.Admission
