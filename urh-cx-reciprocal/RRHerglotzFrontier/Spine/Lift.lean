import RRHerglotzFrontier.Spine.E10RationalCertificate

/-!
The rational part of BX34. Positivity of the reduced form makes the
normal map injective and hence surjective. A density lemma transfers
the resulting bound to real vectors.
-/

set_option autoImplicit false
noncomputable section
namespace URHConditional.RRHerglotzFrontier

open scoped BigOperators

private def rrPull {I J : Type} [Fintype I] (A : I → J → ℚ)
    (x : I → ℚ) (r : J) : ℚ := ∑ i, A i r * x i

private def rrForm {J : Type} [Fintype J] (B : J → J → ℚ) (z : J → ℚ) : ℚ :=
  ∑ r, ∑ s, z r * B r s * z s

private theorem rrPullForm {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℚ) (B : J → J → ℚ) (x : I → ℚ) :
    (∑ i, ∑ j, x i * (∑ r, ∑ s, A i r * B r s * A j s) * x j) =
      rrForm B (rrPull A x) := by
  calc
    _ = ∑ i, ∑ r, ∑ j, ∑ s, x i * (A i r * B r s * A j s) * x j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ j, ∑ s, x i * (A i r * B r s * A j s) * x j :=
      Finset.sum_comm
    _ = ∑ r, ∑ i, ∑ s, ∑ j, x i * (A i r * B r s * A j s) * x j := by
      refine Finset.sum_congr rfl fun _ _ => ?_
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r, ∑ s, ∑ i, ∑ j, x i * (A i r * B r s * A j s) * x j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = rrForm B (rrPull A x) := by
      unfold rrForm rrPull
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

private theorem rrNormalSymm (L : Input) (m : ℕ) (r s : Node L m) :
    normal L m r s = normal L m s r := by
  unfold normal
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private def rrNormalMap (L : Input) (m : ℕ) :
    (Node L m → ℚ) →ₗ[ℚ] (Node L m → ℚ) where
  toFun := rrPull (normal L m)
  map_add' x y := by
    funext r
    simp only [rrPull, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext r
    simp only [rrPull, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rrPullLift (L : Input) (m : ℕ) (z : Node L m → ℚ) :
    rrPull (W L m) (liftVec L m z) = rrNormalMap L m z := by
  funext r
  change rrPull (W L m) (liftVec L m z) r = rrPull (normal L m) z r
  simp only [rrPull, liftVec, normal, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rrAdjoint (L : Input) (m : ℕ) (z : Node L m → ℚ)
    (x : Fin m → ℚ) :
    (∑ i, liftVec L m z i * x i) =
      ∑ r, z r * rrPull (W L m) x r := by
  simp only [liftVec, rrPull, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem rrTestMatrix (L : Input) (m : ℕ) (r s : Node L m) :
    testMatrix L m r s =
      (∑ i, ∑ j, normal L m r i * smallB L m i j * normal L m s j) +
      tau m * normal L m r s := by
  unfold testMatrix
  refine congrArg (fun y : ℚ => y + tau m * normal L m r s) ?_
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_congr rfl fun j _ => by rw [rrNormalSymm L m j s]

private theorem rrScoreForm (L : Input) (m : ℕ) (z : Node L m → ℚ) :
    score L m z = rrForm (smallB L m) (rrNormalMap L m z) +
      tau m * ∑ r, z r * rrNormalMap L m z r := by
  simp only [score, rrTestMatrix, mul_add, add_mul, Finset.sum_add_distrib]
  rw [rrPullForm]
  refine congrArg (fun y : ℚ => rrForm (smallB L m) (rrNormalMap L m z) + y) ?_
  change (∑ i, ∑ j, z i * (tau m * normal L m i j) * z j) =
    tau m * ∑ i, z i * rrPull (normal L m) z i
  simp only [rrPull, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rrNormalSymm L m j i]
  ring

private theorem rrCertForm (L : Input) (m : ℕ) (x : Fin m → ℚ) :
    certEnergy L m x = rrForm (smallB L m) (rrPull (W L m) x) +
      tau m * ∑ i, (x i)^2 := by
  unfold certEnergy reconstructed
  rw [rrPullForm]

/-- The inverse-free identity (C23). -/
theorem score_lift (L : Input) (m : ℕ) (z : Node L m → ℚ) :
    score L m z = certEnergy L m (liftVec L m z) := by
  rw [rrScoreForm, rrCertForm, rrPullLift]
  have h := rrAdjoint L m z (liftVec L m z)
  rw [rrPullLift] at h
  simp only [pow_two, h]

private theorem rrNormalInjective (L : Input) (m : ℕ) (hc : Check L m) :
    Function.Injective (rrNormalMap L m) := by
  have hk : ∀ z, rrNormalMap L m z = 0 → z = 0 := by
    intro z hz
    by_contra hn
    have hp := hc z hn
    rw [rrScoreForm, hz] at hp
    simp [rrForm] at hp
  intro x y he
  apply sub_eq_zero.mp
  apply hk
  rw [map_sub, he, sub_self]

private theorem rrShorter (L : Input) (m : ℕ) (z : Node L m → ℚ)
    (x : Fin m → ℚ) (hz : rrNormalMap L m z = rrPull (W L m) x) :
    (∑ i, (liftVec L m z i)^2) ≤ ∑ i, (x i)^2 := by
  have h : (∑ i, liftVec L m z i * x i) = ∑ i, (liftVec L m z i)^2 := by
    simp only [pow_two]
    rw [rrAdjoint, rrAdjoint L m z (liftVec L m z), rrPullLift, hz]
  calc
    _ = ∑ i, (2 * (liftVec L m z i * x i) - (liftVec L m z i)^2) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (x i - liftVec L m z i)]

/-- Check controls all rational full-space directions. -/
theorem cert_nonneg (L : Input) (m : ℕ) (hc : Check L m) (x : Fin m → ℚ) :
    0 ≤ certEnergy L m x := by
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective (rrNormalInjective L m hc)
    (rrPull (W L m) x)
  have ht : 0 ≤ tau m := by unfold tau; positivity
  calc
    0 ≤ score L m z := by
      by_cases h : z = 0
      · simp [h, score]
      · exact le_of_lt (hc z h)
    _ = certEnergy L m (liftVec L m z) := score_lift L m z
    _ ≤ certEnergy L m x := by
      rw [rrCertForm, rrCertForm L m x, rrPullLift, hz]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (rrShorter L m z x hz) ht)

theorem liftVec_ne_zero (L : Input) (m : ℕ)
    (hW : ∀ i j : Node L m, W L m i.val j = if i = j then 1 else 0)
    (z : Node L m → ℚ) (hz : z ≠ 0) : liftVec L m z ≠ 0 := by
  intro h
  apply hz
  funext i
  have hi := congrFun h i.val
  simpa [liftVec, hW, ite_mul] using hi

theorem cert_nonneg_real (L : Input) (m : ℕ) (hc : Check L m) (x : Fin m → ℝ) :
    0 ≤ approxQuad L m x + (tau m : ℝ) * normSq x := by
  have hd : DenseRange (fun q : Fin m → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (X := fun _ : Fin m => ℚ) (Y := fun _ : Fin m => ℝ)
      (f := fun _ q => (q : ℝ)) fun _ => Rat.denseRange_cast
  refine hd.induction_on (p := fun y => 0 ≤ approxQuad L m y + (tau m : ℝ) * normSq y)
    x ?_ ?_
  · have hf : Continuous (fun y : Fin m → ℝ =>
        approxQuad L m y + (tau m : ℝ) * normSq y) := by
      unfold approxQuad normSq
      fun_prop
    exact isClosed_le continuous_const hf
  · intro y
    have hh : (0 : ℝ) ≤ (certEnergy L m y : ℝ) := Rat.cast_nonneg.mpr (cert_nonneg L m hc y)
    simpa only [certEnergy, approxQuad, normSq, Rat.cast_add, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_pow] using hh

end URHConditional.RRHerglotzFrontier
end
