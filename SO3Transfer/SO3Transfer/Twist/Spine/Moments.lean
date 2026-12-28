import SO3Transfer.Spine.Systems

/-!
For one compact system all the good eigenvalues lie in one number field.
The second estimate is the degree bound on a sum of right translations.
-/
namespace SO3Transfer.Twist

set_option autoImplicit false
noncomputable section

-- The two stabilizer declarations in Spine.Arithmetic are private.
-- Keep their proofs here so the imported modules need no changes.
/-- The scalars preserving a finite rational space form a field.
A nonzero such scalar acts injectively and hence surjectively. -/
private def stabilizerField (W : Submodule ℚ ℂ) [FiniteDimensional ℚ W] :
    IntermediateField ℚ ℂ where
  carrier := {a : ℂ | ∀ w ∈ W, a * w ∈ W}
  zero_mem' := by intro w _; simp
  one_mem' := by intro w hw; simpa using hw
  add_mem' := by
    intro a b ha hb
    change ∀ w ∈ W, a * w ∈ W at ha
    change ∀ w ∈ W, b * w ∈ W at hb
    intro w hw
    rw [add_mul]
    exact W.add_mem (ha w hw) (hb w hw)
  mul_mem' := by
    intro a b ha hb
    change ∀ w ∈ W, a * w ∈ W at ha
    change ∀ w ∈ W, b * w ∈ W at hb
    intro w hw
    rw [mul_assoc]
    exact ha _ (hb w hw)
  algebraMap_mem' := by
    intro r w hw
    rw [← Algebra.smul_def]
    exact W.smul_mem r hw
  inv_mem' := by
    intro a ha w hw
    change ∀ u ∈ W, a * u ∈ W at ha
    by_cases h : a = 0
    · simp [h]
    let m : W →ₗ[ℚ] W :=
      { toFun := fun u => ⟨a * (u : ℂ), ha _ u.property⟩
        map_add' := by
          intro u v
          apply Subtype.ext
          exact mul_add a (u : ℂ) (v : ℂ)
        map_smul' := by
          intro r u
          apply Subtype.ext
          change a * (r • (u : ℂ)) = r • (a * (u : ℂ))
          rw [mul_smul_comm] }
    have hm : Function.Injective m := by
      intro u v e
      have he : a * (u : ℂ) = a * (v : ℂ) :=
        congrArg (fun z : W => (z : ℂ)) e
      exact Subtype.ext (mul_left_cancel₀ h he)
    obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hm ⟨w, hw⟩
    have hu' : a * (u : ℂ) = w := congrArg (fun z : W => (z : ℂ)) hu
    rw [← hu', inv_mul_cancel_left₀ h]
    exact u.property

private theorem stabilizer_finite (W : Submodule ℚ ℂ) [FiniteDimensional ℚ W]
    (w : ℂ) (hw : w ∈ W) (hne : w ≠ 0) :
    FiniteDimensional ℚ (stabilizerField W) := by
  let K := stabilizerField W
  let ev : K →ₗ[ℚ] W :=
    { toFun := fun a => ⟨(a : ℂ) * w, by
        have ha : ∀ u ∈ W, (a : ℂ) * u ∈ W := a.property
        exact ha w hw⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        exact add_mul (a : ℂ) (b : ℂ) w
      map_smul' := by
        intro r a
        apply Subtype.ext
        change (r • (a : ℂ)) * w = r • ((a : ℂ) * w)
        rw [smul_mul_assoc] }
  apply FiniteDimensional.of_injective ev
  intro a b e
  have he : (a : ℂ) * w = (b : ℂ) * w :=
    congrArg (fun z : W => (z : ℂ)) e
  exact Subtype.ext (mul_right_cancel₀ hne he)

/-- A nonzero vector determines one finite extension for the eigenvalues
of all rational matrices for which it is an eigenvector. -/
private theorem field_of_vector {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (hv : ∃ i, v i ≠ 0) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      ∀ (t : ℂ) (A : ι → ι → ℚ), (∀ i, ∑ j, (A i j : ℂ) * v j = t * v i) → t ∈ K := by
  classical
  let W := Submodule.span ℚ (Set.range v)
  have gen (i : ι) : v i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  letI : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range v)
  obtain ⟨i₀, hi₀⟩ := hv
  refine ⟨stabilizerField W, stabilizer_finite W (v i₀) (gen i₀) hi₀, ?_⟩
  intro t A he
  change ∀ w ∈ Submodule.span ℚ (Set.range v), t * w ∈ W
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    rw [← he i]
    apply W.sum_mem
    intro j _
    have hj := W.smul_mem (A i j) (gen j)
    rw [Algebra.smul_def] at hj
    exact hj
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact W.smul_mem r hx

/-- Choose the charts and a nonzero moment before varying the prime. -/
theorem fixed_field (P : CompactSystem) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      ∀ p : ℕ, p.Prime → p ∉ P.exc → satakeValue p (P.param p) ∈ K := by
  classical
  obtain ⟨S, hfin, hs, hr⟩ := finite_charts P.F P.invariant P.locallyConstant P.compactValues
  letI : Fintype S := hfin.fintype
  obtain ⟨x, R, hx⟩ := P.nonzero
  obtain ⟨j, u, he⟩ := hr x
  rw [he, shift_apply] at hx
  have nz : ∃ i : S, ∃ y : Rot, i.val y ≠ 0 := ⟨j, u.g⁻¹ * R, hx⟩
  obtain ⟨d, hv⟩ := vector_nonzero (fun i : S => i.val) nz
  obtain ⟨K, hK, hmem⟩ := field_of_vector (vector (fun i : S => i.val) d) hv
  refine ⟨K, hK, ?_⟩
  intro p hp hep
  obtain ⟨B, hB⟩ := (charts_preserve_sum P.F hs hr (P.eigen p hp hep)).matrix d
  exact hmem _ B hB

/-- The maximum chart norm is attained in the original family. No
self-adjointness or distinctness of the translations is required. -/
theorem eigen_bound (P : CompactSystem) (p : ℕ) (hp : p.Prime) (he : p ∉ P.exc) :
    ‖satakeValue p (P.param p)‖ ≤ (p : ℝ) + 1 := by
  obtain ⟨S, hfin, hs, hr⟩ := finite_charts P.F P.invariant P.locallyConstant P.compactValues
  obtain ⟨x, R, hx⟩ := P.nonzero
  obtain ⟨i, _, _⟩ := hr x
  obtain ⟨f, hf, hmax⟩ := hfin.isCompact.exists_isMaxOn
    (show S.Nonempty from ⟨i.val, i.property⟩) continuous_norm.continuousOn
  have hb (y : Away) : ‖P.F y‖ ≤ ‖f‖ := by
    obtain ⟨j, u, hj⟩ := hr y
    rw [hj]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_
    intro r
    rw [shift_apply]
    exact (j.val.norm_coe_le_norm _).trans (isMaxOn_iff.mp hmax j.val j.property)
  have hpos : 0 < ‖f‖ :=
    (norm_pos_iff.mpr hx).trans_le (((P.F x).norm_coe_le_norm R).trans (hb x))
  obtain ⟨y, hy⟩ := hs hf
  obtain ⟨t, ht⟩ := P.eigen p hp he
  refine le_of_mul_le_mul_right ?_ hpos
  calc
    ‖satakeValue p (P.param p)‖ * ‖f‖ =
        ‖satakeValue p (P.param p) • P.F y‖ := by rw [norm_smul, hy]
    _ = ‖∑ k, P.F (y * t k)‖ := by rw [ht y]
    _ ≤ ∑ k, ‖P.F (y * t k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin (p+1), ‖f‖ := Finset.sum_le_sum fun k _ => hb (y * t k)
    _ = ((p : ℝ) + 1) * ‖f‖ := by simp [nsmul_eq_mul]

end
end SO3Transfer.Twist
