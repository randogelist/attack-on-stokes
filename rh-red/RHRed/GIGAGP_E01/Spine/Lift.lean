import RHRed.GIGAGP_E01.Spine.Shared
import RHRed.GIGAGP_E01.Spine.Envelope
import New.Rows.LiftVolumeHeight

/-!
GIGA_GP E01 · Lift
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The E01 variants keep pointwise bounds and a common comparison scalar.
-/

set_option autoImplicit true

-- New/Rows/Separation.lean L24–27, L83–95
section
seal Finset.univ Finset.sum Finset.prod
open NumberField Multiset Data Int Fintype Real WeilData Data.Pair Additive Function Matrix Sum
variable {P} {D : Data P}
namespace Data

noncomputable def gpForced (D : Data P) (l : ℕ) := D.forcedPart l * log l

lemma gp_norm_trivialLift_sq {j p} (H : @IsRankOne P D p j) :
    GPEnvelope (D.B₀ - D.gpJet) 0 fun _ ↦ ‖trivialLift H.1 .one‖ ^ 2 := by
  unfold gpJet
  obtain ⟨q, -, h⟩ := D.exists_isFlat (RankOneIndex p.z) (by grind [IsRankOne]) 1
  refine ⟨q.intAlgPart h.2 .one / ‖trivialLift H.1 .one‖ ^ 2, by simp,
    (P.exists_algEquiv_norm_eq · |>.elim fun σ e ↦
    (log_norm_map_norm_sq_trivialLift D (RankOneIndex p.z) σ).elim fun _ k ↦
    le_exp_of_log_le ?_), by simp [(isIntegralMeasure_intAlgPart ..).norm_apply_one_le]⟩
  obtain - := k, k _ h.2, k _ H.1, sum_mono fun τ ↦ D.jetSize_le_add
    (by cases j <;> grind [IsRankOne] : D.w 0 τ ≤ p.c τ - p.z + 0)
  simp [h, Pair.intAlgPart, twist_one_spec, denomBound, log_mul, log_div, NeZero.ne, jetSize] at *
  rename_i a b _; obtain ⟨⟨_, _, _, _⟩, _, _, -, _⟩ := And.intro a b; simp only [e]
  linarith [(D.le_of_hasLogBound :
    Real.log D.chosenGroupOrder + D.f * (8 * q.z * Real.log D.gProd + 8) ≤ D.B₀)]

end Data
end

-- New/Rows/HeckeValueHeight.lean L18–23, L149–217
section
open AutChar DoubleCoset Finset Fintype IsUltrametricDist LValueData Matrix LevelPlaces
  QuotientGroup Real Submodule Data.Pair

variable {P} {D : Data P} {l : ℕ} [Fact l.Prime] {E κ n : Type} [Fintype n] {X :
  LValueData D.E n} {m}
  {q : D.Pair} {ϑ} {F : Gf D.E (Fin m) → X.auxPair.FormV} (H : q.IsFlat (Fin m)) {p q₂ q₃ : D.Pair}
namespace Data

seal Finset.univ Finset.sum Finset.prod in
lemma gp_high {θ} (o : D.GPFit θ) (j : D.LiftIndex) (p : D.Pair) (hE : p.IsRankOne j) :
    GPEnvelope (3 * D.B₀ - D.gpJet)
      (fun l ↦ 2 * D.gpUnit l + D.gpBeta l + 2 * D.gpForced l)
      fun ι ↦ (p.ratio ((θ ι).powTwist j))⁻¹ := by
  obtain ⟨f, _, A, H, _⟩ := ofFinite (tameChars D.finite_isChosen.toFinset), D.le_m,
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (card_unit.trans_le D.nat_le_of_hasLogBound), id hE
  choose _ c₁ H₁ using D.exists_isFlat (Fin (2 * p.z - 20))
  have Z := D.exists_isFlat (Fin 4)
  obtain ⟨⟨q₂, c₂, H₂⟩, t, t0, ht, hd⟩ := Z ⟨(D.χ, D.ω), D.chi_hasWeight, by simp_all⟩,
    D.depth_indicator_jet (p.c · - p.z) fun τ ↦ by
      grw [nominalWeight_le_w_sub _ j, ← @w_le_nominalWeight_add _ D j (by grind)]
      norm_cast; grind
  choose _ c₃ H₃ using Z
  obtain ⟨V, e⟩ := IsAlgClosed.exists_pow_nat_eq (∏ χ, Pair.intAlgPart (H₃ χ).2
    .one * (Pair.intAlgPart (H₁ χ).2 .one * (t * q₂.intAlgPart H₂.2 .one))) f.card_pos
  let N := Nat.card (StdClasses (n := Unit) D.chosenLevel)
  have K (l : PrimePadicIso) [PadicPlace l.1] : let ϑ := (θ l).powTwist j; ∃ Ξ,
      AuxPair.IsTestForm _ l.1 Ξ ∧ ‖ιₚ V‖ *
      l.1 ^ (-D.forcedPart l.1) ≤ ‖ιₚ (N ^ 2 * inner ℂ Ξ (Pair.trivialLift H ϑ) / q₂.ratio ϑ)‖ := ?_
  have hV (σ : ℂ ≃+* ℂ) : ‖σ V‖ ≤ exp D.B₀ := by
    choose _ _ _ h using exists_factorisation_le (σ : ℂ →+* ℂ) e 1
    simp at h; grw [h, ht]; repeat grw [norm_conj_intAlgPart_le]
    use D.le_of_hasLogBound D.lt_of_hasLogBound; all_goals apply_assumption
  have GP : GPEnvelope (D.B₀ + D.B₀)
      (fun l ↦ D.gpBeta l + 2 • (D.forcedPart l * log l))
      (fun ι ↦ (q₂.ratio ((θ ι).powTwist j) / ‖Pair.trivialLift H ((θ ι).powTwist j)‖) ^ 2 /
        N ^ 3) := by
    refine ⟨V * star V, by simpa [prod_eq_zero_iff, t0] using congr($e = 0), fun σ ↦
      exp_add .. ▸ map_mul σ .. ▸ norm_mul_le_of_le (hV σ) (hV (.trans starRingAut σ)), ?_⟩
    intro ι
    choose Ξ b h using (@K ι ⟨(complexToCp ι.2).comp ·⟩)
    have := mul_le_mul (h 1) (h starRingAut.toRingHom) (by bound) (by bound)
    grw [exp_add, exp_nsmul, ← show ‖ι.2 (N * _)‖ ≤
      _ from ((o.proj j ι).2 p hE).rank_one_bound _ A (b 1) (b _)]
    simp [rpow_def_of_pos, ι.1.2.pos, exp_neg, ratio_ne_zero_and_real, field, -map_natCast, N,
      ← span_singleton_smul_eq (left_ne_zero_of_smul (trivialLift_ne_zero H .one)).isUnit
      (LValueData.trivialLift _), starProjection_singleton, ↓← Pair.trivialLift.eq_1] at this ⊢
    grw [this]; ring_nf; rfl
  have gpR := o.ratio j q₂ 1 (by simpa [Pair.IsRamified, c₂] using D.omega_zpow_ne_one 1)
  refine (((gp_norm_trivialLift_sq hE).mul
    (GPEnvelope.local_only (gpR.pow 2))).mul GP).mono (by linarith)
      (fun l ↦ by simp [gpForced, nsmul_eq_mul] <;> linarith) fun ι ↦ ?_
  have := @ratio_ne_zero_and_real
  have := @NeZero.ne ℕ
  simp [ratio_eq_intAlgPart_div H, Pair.intAlgPart, denomBound, twist_one_spec, field, *]
  repeat grw [norm_natCast_le_one]; simp
  intro ϑ; let b := (lValueData H ϑ).auxPair.b / (lValueData H₂.2 ϑ).auxPair.b
  obtain ⟨α, x₀, hα, hd⟩ :=
    hd (D.𝔪 ϑ 1 false) (pow_one D.piGBar ▸ D.ideal_untwistedModulus_eq_span) _
  obtain ⟨z, ψ, hr⟩ := exists_twisted_classSum_ge (D.levelPlaces ϑ).chosenPlace _
    (D.finite_isChosen.mem_toFinset.2 ·.2.2.1) ιₚ (modKernel (stdSpace ..) (stdSpace ..) 1 b _
    (Pi.single x₀ 1) (.monomial α 1) ⟨1, ·⟩ 1) le_rfl le_rfl A
  obtain ⟨ψ₃, ψ₁, hψ, h⟩ := exists_factorisation_le ιₚ e ψ
  refine (exists_test_form_inner_kernelForm (H₁ ψ₁) H₂ (H₃ ψ₃) (b := b / ψ.1.1) hE ϑ (o.coprime l) x₀ hα
    (by simp [b, AuxPair.b, ← hψ, c₁, c₃, twist_one_spec, div_div, mul_assoc])).imp fun Ξ ⟨E, T⟩ ↦
    ⟨T, ?_⟩
  have n : stdClassSum (lValueData H ϑ).chosenLevel 1 =
    (N : ℂ) := show stdClassSum D.chosenLevel 1 = _ by simp [classSum, A, N]; rfl
  simp [MvPowerSeries.coeff_apply, Space.jetSeries_apply, modKernel, pairTheta, pairWeil, modDatum,
    n] at hd hr E
  grw [hd, hr, h, ratio_eq_intAlgPart_div H₂.2, Pair.trivialLift, inner_smul_right,
    ← inner_conj_symm, inner_trivialLift _ z]
  simp [map_classSum, hα, theta_eq_inner_kernelForm, division_def, ← mul_classSum, ← classSum_mul,
    α.degree_eq_sum, sum_prod_type, eq_div_of_mul_eq (by simp [N]) (E _)]
  field_simp [t0]
  ring_nf; rfl

-- New/Rows/HeckeValueHeight.lean L224–238. Keep the signs on all three lines.
lemma gp_hecke {θ} (hf : D.GPFit θ) j :
    GPEnvelope (D.k * (3 * D.B₀ - D.gpJet))
      (fun p ↦ D.k * (2 * D.gpUnit p + D.gpBeta p + 2 * D.gpForced p) +
        10 * D.m * D.gpUnit p)
      fun ι ↦ (heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹ := hf.envelope_of_level (((GPEnvelope.prod (s :=
  Ioc (7 * (D.m / 2)) D.heckeCount) fun z _ ↦ gp_high hf j ((linePair j none).lowerPoint
  z) (by simp [IsRankOne, HasLiftRank, Pair.lowerPoint, linePair]; grind [heckeCount, le_m])).mul
  (.prod (s := univ.sigma (Ioc 0 <| Option.elim · (7 * (D.m / 2)) D.eSign)) fun x _ ↦
  GPEnvelope.local_only (hf.ratio j ((linePair j x.1).lowerPoint x.2) (x.1.getD 1)
  (by cases x.1 <;> exact omega_zpow_ne_one _ (by simp [Int.natAbs_mul]; grind))))).pow
    2) (by simp [eSign, heckeCount, Even.two_dvd, m_even, k_even] <;> grind)
    (fun l ↦ by simp [eSign, heckeCount, Even.two_dvd, m_even, k_even] <;> grind) fun ι n ↦
  ⟨-∑ i, (linePair j i).z ^ 2, by
  simp [heckeValueProd,
    twist_one_spec, ↓lValueProd_eq _ _ ((θ ι).powTwist j).1, ↓_root_.zpow_neg, ↓zpow_natCast,
    Finset.prod_sigma, prod_pow, heckeCount, ← prod_Ioc_consecutive _ zero_le le_self_add, show ∀ s,
    Icc 1 (linePair j s).z = Ioc 0 (s.elim D.heckeCount D.eSign) by rintro ⟨⟩ <;> rfl] at n ⊢
  simp [*, field]; ring!⟩

end Data
end

-- New/Rows/LiftVolumeHeight.lean L15–16, L39–41, L103–127
section
open Module ComplexConjugate Finset Function PolyRep IsAlgClosed LinearMap Matrix NumberField
  AuxPair Real Space LevelPlaces.LevelForm
namespace Data
variable {P} {D : Data P} {j : D.LiftIndex} {ϑ : D.Twist} {gl : Tables j →ₗ[ℂ]
  (D.auxPair ϑ j).FormV} {L : Submodule ℂ _} {β} (sep : ∀ z : L, gl.adjoint z = 0 → z = 0)
  (tst : ∀ (z : SubmoduleElem L), (D.auxPair ϑ.toTameChar j).IsTested D.e₀ Lᗮ (gl ((adjoint gl) z)))

noncomputable def gpLiftCost (D : Data P) (p : ℕ) : ℝ :=
  D.rowDim * (D.r * D.gpBeta p + D.k *
    (2 * D.gpUnit p + D.gpBeta p + 2 * D.gpForced p) + 10 * D.m * D.gpUnit p)

-- Separate this ordinary finite-dimensional linear algebra calculation
-- from the dependent modular-form types of the caller.
private lemma gp_adjoint_apply_eq {T U V : Type*}
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [Module.Finite ℂ T]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    {gl : T →ₗ[ℂ] V} {u : U →ₗ[ℂ] V} {A : T →ₗ[ℂ] U} {γ : ℂ}
    (ad : u.adjoint ∘ₗ gl = γ • A) (y : U) :
    A.adjoint (conj γ • y) = gl.adjoint (u y) := by
  calc
    _ = conj γ • A.adjoint y := A.adjoint.map_smul _ _
    _ = _ := by
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply] using
        (congrArg (fun f : U →ₗ[ℂ] T => f y) (adjoint_comp_eq_conj_smul ad)).symm

set_option maxHeartbeats 8000000 in
set_option diagnostics true in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxSynthPendingDepth 3 in
lemma gp_lift {θ} (O : D.GPFit θ) (j : D.LiftIndex) :
    GPEnvelope D.gpLiftArch D.gpLiftCost fun ι ↦
      D.liftVolume 1 j / D.liftVolume (θ ι) j := by
  unfold gpLiftArch gpLiftCost
  rw [D.finrank_rows_eq_finrank_goodForms j, liftVolume, show TameChar.pow _ j =
    .one by rw [TameChar.pow]; congr <;> apply one_pow]
  obtain ⟨γ, A, gl, H, ad, sur, tst, int, S⟩ := exists_comparison_forms j
  have d ϑ := finrank_range_of_inj (f := D.goodLift ϑ j) (by simp [auxLift_injective])
  replace tst (ϑ : D.Twist) (y : SubmoduleElem (D.goodForms (D.spaceW j))) :=
    (gp_adjoint_apply_eq (gl := gl ϑ) (u := D.goodLift ϑ.toTameChar j)
      (A := A) (γ := γ ϑ) (ad ϑ) y) ▸ tst ϑ (conj (γ ϑ) • y)
  let u (ϑ : D.Twist) := (compressedGramOp (smallHookNumber j) (D.goodLift ϑ j).range (gl ϑ)).det
  have V ϑ : _ * u ϑ = _ := adjoint_comp_eq_conj_smul (ad ϑ) ▸ d ϑ ▸ det_compressedGramOp _
  have T ϑ := right_ne_zero_of_mul ((V ϑ).trans_ne (by simp [H,
    normDet_eq_zero_iff_ker_ne_bot, ← orthogonal_range, range_eq_top.2 sur]))
  have sep ϑ z (h : (gl ϑ).adjoint z.1 = 0) :=
    ker_eq_bot'.1 (equivOfDetNeZero _ (T ϑ)).ker z (by simp [compressedGramOp, h])
  have ord : GPEnvelope (Module.finrank ℂ (D.goodForms (D.spaceW j)) * (2 * (D.r * D.B₀)))
      (fun p ↦ Module.finrank ℂ (D.goodForms (D.spaceW j)) * (D.r * D.gpBeta p))
      (fun ι ↦ u ((θ ι).powTwist j) / u 1) := by
    refine ⟨u 1, T 1, d _ ▸ norm_det_compressedGramOp_arch_le (sep 1)
      (fun | ⟨_, y, rfl⟩ => tst 1 y) rfl S, fun ι ↦ ?_⟩
    exact mul_div_cancel₀ _ (T 1) ▸ d _ ▸ norm_det_compressedGramOp_padic_le (sep _)
      (fun | ⟨_, y, rfl⟩ => tst _ y) ι (int _ · _ · (O.coprime ι)) (O.proj j ι).1
  refine O.envelope_of_level (ord.mul ((gp_hecke O j).pow (Module.finrank ℂ (D.goodForms (D.spaceW j)))))
    (by exact le_of_eq (by ring)) (fun l ↦ by simp only [Pi.add_apply]; exact le_of_eq (by ring))
    fun ι n ↦ ⟨0, by
    have := div_ne_zero_iff.1 n; simp [← (H _).2, field, div_pow, V 1, *]
    erw [V ((θ ι).powTwist j)]; simp; ring⟩

end Data
end
