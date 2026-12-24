import RHRed.GIGAGP_E01.Spine.Envelope
import RHRed.GIGAGP_E01.Spine.Short
import RHRed.GIGAGP_E01.Spine.Grid

/-!
GIGA_GP E01 · Direct
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The E01 variants keep pointwise bounds and a common comparison scalar.
-/

set_option autoImplicit true

-- New/Heights/OneDeterminant.lean L129–149
section
open Module InnerProductSpace Finset EuclideanSpace Complex Matrix WithLp Fintype AddChar Submodule
  OrthonormalBasis LinearMap
open Real NormedField
variable {Θ V W S : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [Module.Finite ℂ V] [Module.Finite ℂ W]

lemma gp_one_determinant {θ : _ → Θ} {H : Θ → Type} [∀ ϑ, NormedAddCommGroup (H ϑ)] [∀ ϑ,
  InnerProductSpace ℂ (H ϑ)] (u : ∀ ϑ, W →ₗ[ℂ] H ϑ) {o} (hu : (⇑(u o)).Injective) [Fintype S] {x :
  S → W} (i : LinearIndependent ℂ x) (hk : finrank ℂ W = card S) {α : ℝ} {g : ℕ → ℝ} (hα : ∀ σ : ℂ ≃+* ℂ, ‖σ
  (gram ℂ (u o ∘ x)).det‖ ≤ Real.exp α) {γ : _ → ℂ} (γ0 : ∀ ι, γ ι ≠ 0) (hγ : GPEnvelope 0 g fun ι ↦ (‖γ
  ι‖ ^ 2 :)⁻¹) {e : ℕ → ℝ} (Λ : ∀ ι : PrimePadicIso, (ℂ →+* ℂ_[ι.1]) →
  Set (H (θ ι))) (k : ℕ) (w : ∀ ι j, ∀ x ∈ Λ ι (j.comp (starRingEnd ℂ)), ∀ y ∈ Λ ι j, ‖j ⟪x, y⟫_ℂ‖ ≤
  1) (l : ∀ ι j, ∃ m, Real.exp (-e ι.1) * ‖j (γ ι)‖ ^ k ≤ ‖j (det m)‖ ∧ ∀ i, ∑ l, m i l • u _ (x
  l) ∈ Λ ι j) : GPEnvelope (α + ↑k * 0) ((2 • e) + fun p ↦ k * g p) fun ι ↦ (u (θ ι)).normDet ^ 2 / (u o).normDet ^ 2 := by
  have Z := det_gram_ne_zero_iff_linearIndependent.2 (i.map_injOn _ hu.injOn)
  refine (IsUnit.div_mul_cancel (by simp [Pi.isUnit_iff, *]) _).subst
    (GPEnvelope.mul (a := α) (b := 2 • e) ⟨_, Z, hα, fun ι ↦ ?_⟩ (hγ.pow k))
  -- at `ι`, the products of the integral combinations for `j ∘ conj` and for `j` are integral
  choose m a b using l ι
  let j := complexToCp ι.2
  have : ‖j (_ᴴᵀ * (_ * (m j)ᵀ)).det‖ ≤ 1 := IsIntMatrix.det_mem (R := valuation.integer.comap j)
    fun i k ↦ star_dotProduct_gram_mulVec (u _ ∘ x) (m _ i) _ ▸ w ι j _ (b ..) _ (b ..)
  -- the Gram determinant is the squared volume (`⟨.neg _⟩`: minus the standard orthonormal basis)
  simp [gram, ← by simpa [normDet_comp_of_finrank_eq, gram, *] using (u · ∘ₗ
    (PiLp.basisFun 2 ..).constr ℂ x |>.normDet_sq_eq_det_gram ⟨.neg _⟩), ← (γ ι).conj_mul'] at *
  grw [← j.comp_apply, ← a, ← a] at *
  simp [j, Z, field, mul_pow, Real.exp_neg, ← Real.exp_nsmul] at *; bound

end

-- New/Endgame/LongForms.lean L39–58
section
open Finset LinearMap Real Submodule LevelPlaces.LevelForm

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxSynthPendingDepth 3 in
set_option diagnostics true in
lemma Data.gp_direct {P} {D : Data P} {n nt : ℕ} {y : Fin n → D.rows} {δ V : ℝ}
    (i : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.rowDim ≤ n)
    (I : D.GPIndexLe y nt δ) (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V)
    {θ} (o : D.GPFit θ) :
    GPEnvelope (V + D.rowDim * D.b)
      (fun p ↦ 2 * D.gpIndex nt p + 4 * (D.rowDim : ℝ) * D.m * D.m * D.t * D.gpUnit p)
      fun ι ↦ D.𝔷 (θ ι) / D.𝔷 (1 : D.MFoldTwist) := by
  letI : NormedAddCommGroup (SubmoduleElem D.rows) := D.rows.normedAddCommGroup
  letI : InnerProductSpace ℂ (SubmoduleElem D.rows) := Submodule.innerProductSpace D.rows
  obtain ⟨⟨he, HI⟩, γ, hγ, s⟩ := I, D.gp_crude_rows
  -- the basis: `z a` is the good part of the auxiliary form `ψ a`
  choose k z ψ J c using exists_extend_basis_of_span_eq_top i ((s ▸ span_image
    (D.goodProjTranslate 1)).trans (by simp [range_smul, NeZero.ne, Module.End.one_eq_id]; rfl))
  choose ψ hψ ez using ψ
  -- size and completion; the matrices of the index, extended by the scalar of the auxiliary forms
  refine (gp_one_determinant (θ := θ) (o := (1 : D.MFoldTwist))
    (W := SubmoduleElem D.rows) (e := D.gpIndex nt) D.Θ (by simp) J (by simpa) (fun _ ↦ norm_map_det_gram_le fun σ ↦
    Sum.comp_elim .. ▸ covolumeSq_elim_le (ez · ▸ normSqAt_goodProjTranslate_le ((hψ _).2 σ))
    (hV σ)) (by simp) (GPEnvelope.local_only (hγ θ o)) (fun _ j ↦ (integralForms ⟨j⟩).carrier) k (fun ι j _ a _ b ↦ ?_)
    fun ι j ↦ (HI _ ⟨j⟩ _ (o.coprime ι)).imp' ((algebraMap ..).mapMatrix · |>.fromBlocks 0 0 ((γ (θ ι) /
    γ 1 : ℂ) • 1)) fun _ ↦ .imp (by grw [·]; simp [← RingHom.map_det, -RingHom.mapMatrix_apply])
    (by simpa [Matrix.one_apply] using! And.intro · fun a ↦ ez a ▸
    goodProjTranslate_mem_integralForms ⟨j⟩ ((hψ a).1 _ _ ⟨j⟩ (o.coprime ι)) 1)).mono (by
    simp [c, field] at *
    grw [(D.le_of_hasLogBound : _ + _ ≤ 4⁻¹ * D.b ^ 3)]
    nlinarith [D.logB.exp_pos]) (fun l ↦ by
    have hku : k ≤ D.rowDim := by rw [show D.rowDim = n + k from c]; omega
    have hk : (k : ℝ) ≤ D.rowDim := by exact_mod_cast hku
    have h0 := D.gpUnit_nonneg l
    simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_mul]
    grw [hk] <;> first | exact le_of_eq (by simp only [Pi.mul_apply, Pi.ofNat_apply]; ring) | positivity) (fun _ ↦ le_rfl)
  simpa using (norm_inner_le_one _ _ ⟨j⟩
    (fun g ↦ by erw [D.classAut_eq_bot_of_le_chosenLevel (Subgroup.map_mono fun _ h ↦
    funext fun _ ↦ (h (.inl _) ⟨⟩).2) (by bound [D.card_Y_le .refl])]) a b :)
end
