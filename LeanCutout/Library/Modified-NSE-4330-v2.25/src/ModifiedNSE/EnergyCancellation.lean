import ModifiedNSE.Dynamics

/-! Finite Fourier triad cancellation for scalar advection and projected velocity. -/

set_option autoImplicit false
open scoped BigOperators

noncomputable section
namespace ModifiedNSE

variable {d : ℕ}

private theorem energy_latticeSq_neg (k : Mode d) : latticeSq (-k) = latticeSq k := by
  simp [latticeSq]

private theorem energy_neg_mem {N : ℕ} {k : Mode d} (hk : k ∈ unitModes d N) :
    -k ∈ unitModes d N := by
  classical
  unfold unitModes at hk ⊢
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hk ⊢
  obtain ⟨⟨q, rfl⟩, hn, hsq⟩ := hk
  refine ⟨⟨fun i => ⟨2 * N - (q i).val, by have hi := (q i).isLt; omega⟩, ?_⟩,
    neg_ne_zero.mpr hn, ?_⟩
  · funext i
    change ((2 * N - (q i).val : ℕ) : ℤ) - (N : ℤ) =
      -(((q i).val : ℤ) - (N : ℤ))
    have hi := (q i).isLt
    omega
  · rwa [energy_latticeSq_neg]

private def energyPair (v : Coeff d) (p q : Mode d) : ℂ :=
  ∑ j : Fin d, v p j * (q j : ℂ)

private theorem energyPair_sub (v : Coeff d) (p q r : Mode d) :
    energyPair v p (q - r) = energyPair v p q - energyPair v p r := by
  simp [energyPair, mul_sub, Finset.sum_sub_distrib]

private theorem energyPair_neg (v : Coeff d) (p q : Mode d) :
    energyPair v p (-q) = -energyPair v p q := by
  simp [energyPair]

/-- A single scalar transported by the Fourier velocity v, with the same
period-one derivative normalization as transportMode. -/
def scalarTransportMode (N : ℕ) (v : Coeff d) (w : Mode d → ℂ) (k : Mode d) : ℂ :=
  ∑ p ∈ unitModes d N, (∑ j : Fin d, v p j * ((k j - p j : ℤ) : ℂ)) *
    ((2 * Real.pi : ℝ) : ℂ) * Complex.I * w (k - p)

private def energyTriad (v : Coeff d) (w : Mode d → ℂ) (p k : Mode d) : ℂ :=
  star (w k) * (energyPair v p (k - p) * ((2 * Real.pi : ℝ) : ℂ) *
    Complex.I * w (k - p))

private theorem energyTriad_swap (v : Coeff d) (w : Mode d → ℂ) (p k : Mode d)
    (hr : ∀ q, w (-q) = star (w q))
    (hs : (∑ j : Fin d, (p j : ℂ) * v p j) = 0) :
    energyTriad v w p (p - k) = -energyTriad v w p k := by
  have hsub : p - k - p = -k := by abel
  have hswap : p - k = -(k - p) := by abel
  have hself : energyPair v p p = 0 := by
    simpa [energyPair, mul_comm] using hs
  have hpair : energyPair v p (k - p) = energyPair v p k := by
    rw [energyPair_sub, hself, sub_zero]
  unfold energyTriad
  rw [hsub, energyPair_neg, hswap, hr, star_star, hr, hpair]
  ring

/-- For real scalar coefficients, the complete complex power of finite
solenoidal advection vanishes. The support condition is needed only for w. -/
theorem scalarTransport_energy_zero (N : ℕ) (v : Coeff d) (w : Mode d → ℂ)
    (hsupp : ∀ k, k ∉ unitModes d N → w k = 0)
    (hreal : ∀ k, w (-k) = star (w k))
    (hsol : ∀ k, (∑ i : Fin d, (k i : ℂ) * v k i) = 0) :
    (∑ k ∈ unitModes d N, star (w k) * scalarTransportMode N v w k) = 0 := by
  classical
  have hinner (p : Mode d) : (∑ k ∈ unitModes d N, energyTriad v w p k) = 0 := by
    let s := (unitModes d N).filter (fun k => k - p ∈ unitModes d N)
    have hfilter : (∑ k ∈ s, energyTriad v w p k) =
        ∑ k ∈ unitModes d N, energyTriad v w p k := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hnot
      have ho : k - p ∉ unitModes d N := fun hkp =>
        hnot (Finset.mem_filter.mpr ⟨hk, hkp⟩)
      simp [energyTriad, hsupp (k - p) ho]
    have hmem (k : Mode d) (hk : k ∈ s) : p - k ∈ s := by
      obtain ⟨hk, hkp⟩ := Finset.mem_filter.mp hk
      apply Finset.mem_filter.mpr
      constructor
      · have he : p - k = -(k - p) := by abel
        rw [he]
        exact energy_neg_mem hkp
      · have he : p - k - p = -k := by abel
        rw [he]
        exact energy_neg_mem hk
    have hsum : (∑ k ∈ s, energyTriad v w p k) =
        ∑ k ∈ s, -energyTriad v w p k := by
      apply Finset.sum_nbij' (fun k => p - k) (fun k => p - k) hmem hmem
      · intro k hk
        abel
      · intro k hk
        abel
      · intro k hk
        rw [energyTriad_swap v w p k hreal (hsol p), neg_neg]
    rw [Finset.sum_neg_distrib] at hsum
    have hz : (∑ k ∈ s, energyTriad v w p k) = 0 := by
      have hr := congrArg Complex.re hsum
      have hi := congrArg Complex.im hsum
      apply Complex.ext <;> simp only [Complex.neg_re, Complex.neg_im,
        Complex.zero_re, Complex.zero_im] at * <;> linarith
    rwa [hfilter] at hz
  unfold scalarTransportMode
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ p ∈ unitModes d N, ∑ k ∈ unitModes d N, energyTriad v w p k) = 0
  simp [hinner]

/-- Projecting a vector at an active wave number leaves its pairing with a
solenoidal test coefficient unchanged. -/
theorem lerayMode_solenoidal_pairing (k : Mode d) (hk : k ≠ 0) (c z : Fin d → ℂ)
    (hsol : (∑ i : Fin d, (k i : ℂ) * c i) = 0) :
    (∑ i : Fin d, star (c i) * lerayMode k z i) =
      ∑ i : Fin d, star (c i) * z i := by
  classical
  have hstar : (∑ i : Fin d, star (c i) * (k i : ℂ)) = 0 := by
    simpa only [star_sum, star_mul, star_intCast, star_zero] using congrArg star hsol
  simp only [lerayMode, hk, if_false]
  simp_rw [mul_sub, div_eq_mul_inv, ← mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hstar]
  simp

/-- The projected nonlinear term contributes zero power in every dimension. -/
theorem projectedTransport_energy_zero (N : ℕ) (v : Coeff d)
    (hsupp : ∀ k, k ∉ unitModes d N → ∀ i, v k i = 0)
    (hreal : ∀ k i, v (-k) i = star (v k i))
    (hsol : ∀ k, (∑ i : Fin d, (k i : ℂ) * v k i) = 0) :
    (∑ k ∈ unitModes d N, ∑ i : Fin d,
      (star (v k i) * lerayMode k (transportMode N v k) i).re) = 0 := by
  classical
  have hu : (∑ k ∈ unitModes d N, ∑ i : Fin d,
      star (v k i) * transportMode N v k i) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i hi
    exact scalarTransport_energy_zero N v (fun k => v k i)
      (fun k hk => hsupp k hk i) (fun k => hreal k i) hsol
  have hp : (∑ k ∈ unitModes d N, ∑ i : Fin d,
      star (v k i) * lerayMode k (transportMode N v k) i) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) hu
    intro k hk
    have hk0 : k ≠ 0 := by
      unfold unitModes at hk
      exact (Finset.mem_filter.mp hk).2.1
    exact lerayMode_solenoidal_pairing k hk0 (v k) (transportMode N v k) (hsol k)
  simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re hp

end ModifiedNSE
