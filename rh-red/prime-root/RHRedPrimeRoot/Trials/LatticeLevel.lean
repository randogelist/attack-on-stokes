import New.Filling.StandardLevel
import RHRed.Reduce

/-!
Experimental replacement for `IntegralPlace.exists_isLatticeLevel`.
The ordinary PrimeRoot endpoint does not import this module.

Adapted from New/Filling/StandardLevel.lean of the compact GRH proof by
Levent Alpöge with Claude, copyright 2026 Anthropic, PBC. Apache 2.0.
See the compact project's NOTICE and LICENSE.

Separate the exceptional two-dimensional plane from the orthonormal part
before multiplying the Gram matrices. Carry integrality through the three
factors of the floor basis without expanding the entries of their product.
-/

open Filter Fintype Level MatMul Matrix MeasureTheory NNReal Place Pointwise SemilocalField Sum
  Topology MeasureTheory.Measure

attribute [local simp] HyperbolicBasis.floorBasis Finset.mul_sum IsIntMatrix mul_mem
  IntegralPlace.data_mem flatChart IsStarStable.star_mem Size.HasMatSize Size.vecsOfSize
  ascConv funext_iff inclMatrix intVectors ite_mem mul_add mul_assoc sub_mem sum_mem

variable {ι : Type} {𝔰 : Shape} [Fintype ι] {m : ℕ}
variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {g : Aˣ}

set_option maxHeartbeats 0 in
/-- At a finite place, for self-conjugate N in R and a self-conjugate unit g of A lying in R,
and |κ| = |ι| + 2m + 1, the form in the lattice basis has a lattice level
`IntegralPlace.IsLatticeLevel` of modulus g. -/
lemma IntegralPlace.latticeLevelByBlocks {N} [IsHermUnit (latMiddleGram 𝔰 N).splitGram] (hN :
  N ∈ R ∧ star N = N) (hg : g.1 ∈ R ∧ star g.1 = g) (hm : 𝔰.k = card ι + 2 * m + 1) : ∃ F :
  Level ι (latMiddleGram 𝔰 N) m, P.IsLatticeLevel F ∧ F.g = g := by
  obtain ⟨⟨c, hc, e⟩, u, f⟩ := P.isAdelic.exists_norm_neg_one, isUnimodular_latMiddleGram 𝔰 hN,
    (equivOfCardEq (by simp +arith [hm]) : SplitIndex m ι ≃ {i // 𝔰.k₀ ≠ i})
  let E := inclMatrix A (![inl 𝔰.k₀, inr ()] ⊕ᵥ (inl <| f ·)) * @fromBlocks _ (SplitIndex m ι) _
    (SplitIndex m ι) A !![-1, -N * P.τ; 0, 1] 0 0 (fromBlocks 1 (fromCols 0 (P.τ • 1))
    (fromRows 0 (c • 1)) (fromBlocks 1 0 0 ((-star P.τ * c) • 1)))
  have hE : IsIntMatrix R E := .mul (by simp) (by simp [*])
  have restricted : (latMiddleGram 𝔰 N).submatrix
      (![inl 𝔰.k₀, inr ()] ⊕ᵥ (inl <| f ·)) (![inl 𝔰.k₀, inr ()] ⊕ᵥ (inl <| f ·)) =
      fromBlocks !![0, -1; -1, -N] 0 0 (1 : Matrix (SplitIndex m ι) (SplitIndex m ι) A) := by
    simp [entrywise, latMiddleGram, diagonal, (f _).2.symm, Subtype.val_inj] <;> grind
  let F : HyperbolicBasis ι (latMiddleGram 𝔰 N) m := ⟨E, by
    rw [gram_mul, gram_inclMatrix, restricted]
    simp [entrywise] <;> grind, by lia, by grind [md_det_eq_one, u.2]⟩
  have floorInt : IsIntMatrix R (F.floorBasis 𝔰.top) := by
    rw [HyperbolicBasis.floorBasis]
    exact .mul (.mul (by simp) (by simp [F, hE _, diagonal])) (by simp)
  let l := 𝔰.besselFrame 𝔰.top; let x : 𝔰.BesselIndex → A := Pi.single (𝔰.indexX₀ 𝔰.k₀) (-1)
  let J := (latMiddleGram 𝔰 N).splitGram; let φ p :=
    F.floorBasis 𝔰.top *ᵥ flatChart (hyperbolicGram _ 1) (P.skewUnitMul (J l l)) p
  obtain ⟨t, hx⟩ : (∀ p, φ p 𝔰.z = p.1.1) ∧ star x ᵥ* J = Pi.single l 1 ∧ x l = 0 :=
    by simp +zetaDelta [entrywise, splitGram, latMiddleGram, diagonal]
  have M := measurable_unitary_of_coe (f := fun p ↦
    U.of IsHermUnit.isUnit _ (exists_eichler_orbitPoint_eq (e := φ p) hx).1) (by fun_prop)
  have C := isClosed_of_entries_eq_one (J := J) (mem_floorGroup (l := 𝔰.n))
  have w := MeasurableEmbedding.subtype_coe C.measurableSet
  let ν : Measure besselH := .inv (haarMeasure ⟨⟨_, unitaryLevel_open_compact.2.inv.preimage_val
    C⟩, 1, by simp [unitaryLevel_open_compact.1.preimage_val.interior_eq]⟩)
  have n := (w.map_apply ν (unitaryLevel R 1 J)).trans ((inv_apply ..).trans haarMeasure_self)
  refine ⟨.mk F _ _ g _ _ _ (neZero_measureH := ⟨(by simp [·] at n)⟩) ⟨(ae_map_iff M.aemeasurable
    measurableSet_floorGroup).2 (.of_forall fun _ ↦ (exists_eichler_orbitPoint_eq hx).2.1 fun i
    k ↦ by simp [φ, ← mulVec_mulVec]; exact Finset.sum_eq_zero (by simp; grind [floorOf])),
    (Measure.map_map (by fun_prop) M).trans (.trans (Measure.map_congr
    ((quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_fst.ae ae_isUnit)).mono fun p k ↦
    (exists_eichler_orbitPoint_eq hx).2.2 ?_ (by simpa [t])))
    (Measure.map_map (g := mulVec _) (by fun_prop) (by fun_prop)).symm)⟩ ⟨w.ae_map_iff.2 (by simp),
    fun s k ↦ (mconv_dirac ..).trans ((w.2.measurePreserving _).of_semiconj
    (measurePreserving_mul_right ν ⟨s, k⟩) (by tauto) (by fun_prop)).2, fun y ↦ by
    simp_rw [← n, w.map_apply]; exact measure_le_of_div_mem fun x ⟨v, b, c⟩ ↦ ⟨x, fun k ⟨w, e, f⟩ ↦
      mem_unitaryLevel_of_besselU_mul (mul_mem e ((besselS_le_normalizer_besselU
      (mem_unitriGroup_of_mem_floorGroup (k / x).2) _).1 (inv_mem b))) (k / x).2 (by
      simpa [div_eq_mul_inv] using div_mem f c)⟩⟩ hg.2 ⟨intVectors_open_compact_vol.1, by simp,
    intVectors_open_compact_vol.2.1.closure⟩ ⟨unitaryLevel_open_compact.2,
    unitaryLevel_open_compact.1.mul_left.measurableSet⟩, ⟨⟨u.splitGram, hE, hg⟩, ⟨.trans (by
    simp [intVectors_open_compact_vol, -intVectors]) ((measure_mono (s := (intUnits ×ˢ intVectors R
    _) ×ˢ {b | b.1 ∈ R}) ?_).trans (le_map_apply M.aemeasurable _)), by tauto⟩, x, hx⟩, rfl⟩
  · dsimp; erw [star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, F.gram_floorBasis,
      form_flatChart] <;> simp +zetaDelta [k]
  rintro ⟨⟨_, w⟩, b⟩ ⟨⟨⟨d, v, r, rfl⟩, y⟩, a⟩
  refine (fun c : ∀ i, φ ((v, w), b) i ∈ R ↦ u.splitGram.mem_unitaryLevel ?_ ?_) (floorInt.mulVec
    ?_) <;> simp (maxDischargeDepth := 19) [-sum_sum_type, entrywise, vecMulVec_apply, add_mem,
    vecMul, x, u.splitGram.isIntMatrix _, F, hE _, J, y _, a.out, *]

#print axioms IntegralPlace.latticeLevelByBlocks

/- Compare only the two local declarations here. The full dependency
closure can still change after the replacement is packed into RH. -/
set_option maxHeartbeats 0 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let some old := env.find? ``IntegralPlace.exists_isLatticeLevel |
    throwError "Missing original lattice level theorem"
  let some candidate := env.find? ``IntegralPlace.latticeLevelByBlocks |
    throwError "Missing block proof"
  unless old.levelParams == candidate.levelParams && old.type == candidate.type do
    throwError "The lattice level interface changed"
  let before ← RHRed.inspectDecl old
  let after ← RHRed.inspectDecl candidate
  if after.deps.contains old.name then
    throwError "The block proof calls the original theorem"
  Lean.logInfo m!"Lattice level local compound nodes {before.size} → {after.size}"
