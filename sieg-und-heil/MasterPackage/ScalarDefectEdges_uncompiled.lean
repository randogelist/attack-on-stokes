import MasterPackage.ReducedCanonicalGPMasterV31

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology

namespace MasterPackage.ScalarDefectEdges_uncompiled

open LanglandsAssembly SectorIdentity SectorIdentityMinimal
open GPTraceMomentRib MomentBKQRRib CanonicalGPHVRRib
open CanonicalAllSectorGPMasterV28 AHVRCanonicalGPBridgeV26
open ReducedCanonicalGPMasterV31 AffinePrimePowerStrippingV31

/-! SOURCE ONLY — UNCOMPILED.
A bounded scalar metrizes coordinatewise convergence of a countable real
tower. This is a genuine aggregation theorem (no uniform bound on the original
tower is required). It supplies no analytic proof that the defect vanishes. -/

def taskWeight (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

theorem taskWeight_pos (m : ℕ) : 0 < taskWeight m := by
  unfold taskWeight
  positivity

theorem taskWeight_le_one (m : ℕ) : taskWeight m ≤ 1 := by
  unfold taskWeight
  apply (div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)).2
  have hm : (0 : ℝ) ≤ (m : ℝ) := by positivity
  linarith

def clippedError (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r m : ℕ) : ℝ :=
  min (taskWeight m) |a r m - b m|

def countableDefect (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r : ℕ) : ℝ :=
  sSup (Set.range (clippedError a b r))

theorem clippedError_nonneg (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r m : ℕ) :
    0 ≤ clippedError a b r :=
  le_min (taskWeight_pos m).le (abs_nonneg _)

theorem clippedError_bddAbove (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r : ℕ) :
    BddAbove (Set.range (clippedError a b r)) := by
  refine ⟨1, ?_⟩
  rintro x ⟨m, rfl⟩
  exact (min_le_left _ _).trans (taskWeight_le_one m)

theorem clippedError_le_defect (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r m : ℕ) :
    clippedError a b r m ≤ countableDefect a b r :=
  le_csSup (clippedError_bddAbove a b r) ⟨m, rfl⟩

theorem countableDefect_nonneg (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r : ℕ) :
    0 ≤ countableDefect a b r :=
  (clippedError_nonneg a b r 0).trans (clippedError_le_defect a b r 0)

theorem countableDefect_le_one (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (r : ℕ) :
    countableDefect a b r ≤ 1 := by
  apply csSup_le
  · exact ⟨_, ⟨0, rfl⟩⟩
  · rintro x ⟨m, rfl⟩
    exact (min_le_left _ _).trans (taskWeight_le_one m)

private theorem finitePrefixUniform (P : ℕ → ℕ → Prop) (K : ℕ)
    (h : ∀ m : ℕ, m < K → ∃ N : ℕ, ∀ r : ℕ, N ≤ r → P r m) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ m : ℕ, m < K → P r m := by
  induction K with
  | zero =>
    exact ⟨0, fun r hr m hm => by omega⟩
  | succ K ih =>
    obtain ⟨N, hN⟩ := ih (fun m hm => h m (by omega))
    obtain ⟨M, hM⟩ := h K (by omega)
    refine ⟨max N M, ?_⟩
    intro r hr m hm
    by_cases hmk : m < K
    · exact hN r (le_trans (le_max_left N M) hr) m hmk
    · have heq : m = K := by omega
      subst m
      exact hM r (le_trans (le_max_right N M) hr)

theorem COUNTABLE_DEFECT_TENDSTO_ZERO_IFF
    (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) :
    Tendsto (countableDefect a b) atTop (𝓝 0) ↔
      ∀ m : ℕ, Tendsto (fun r : ℕ => a r m) atTop (𝓝 (b m)) := by
  constructor
  · intro h m
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    let δ : ℝ := min ε (taskWeight m)
    have hδ : 0 < δ := lt_min hε (taskWeight_pos m)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) δ hδ
    refine ⟨N, ?_⟩
    intro r hr
    have hsmall : countableDefect a b r < δ := by
      simpa [Real.dist_eq, abs_of_nonneg (countableDefect_nonneg a b r)] using hN r hr
    have hclip := lt_of_le_of_lt (clippedError_le_defect a b r m) hsmall
    rw [Real.dist_eq]
    by_contra hn
    have habs : ε ≤ |a r m - b m| := le_of_not_gt hn
    have hw : δ ≤ taskWeight m := min_le_right _ _
    have ha : δ ≤ |a r m - b m| := (min_le_left _ _).trans habs
    exact (not_lt_of_ge (le_min hw ha)) hclip
  · intro h
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (ε / 2))
    have hKmul : 1 < (K : ℝ) * (ε / 2) :=
      (div_lt_iff₀ hhalf).mp hK
    have hprefix : ∀ m : ℕ, m < K → ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
        |a r m - b m| < ε / 2 := by
      intro m hm
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (h m)) (ε / 2) hhalf
      exact ⟨N, fun r hr => by simpa [Real.dist_eq] using hN r hr⟩
    obtain ⟨N, hN⟩ := finitePrefixUniform
      (fun r m => |a r m - b m| < ε / 2) K hprefix
    refine ⟨N, ?_⟩
    intro r hr
    have hbound : countableDefect a b r ≤ ε / 2 := by
      apply csSup_le
      · exact ⟨_, ⟨0, rfl⟩⟩
      · rintro x ⟨m, rfl⟩
        by_cases hm : m < K
        · exact (min_le_right _ _).trans (hN r hr m hm).le
        · have hmcast : (K : ℝ) ≤ (m : ℝ) + 1 := by
            exact_mod_cast (show K ≤ m + 1 by omega)
          have hmul := mul_le_mul_of_nonneg_right hmcast hhalf.le
          have hw : taskWeight m ≤ ε / 2 := by
            unfold taskWeight
            apply (div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)).2
            nlinarith
          exact (min_le_left _ _).trans hw
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (countableDefect_nonneg a b r)]
    linarith

def sectorDefect (G : GPTraceMomentData) (s : MasterSector) : ℕ → ℝ :=
  countableDefect (G.traceMoment s) (G.targetTraceMoment s)

theorem SECTOR_DEFECT_IFF_GP (G : GPTraceMomentData) (s : MasterSector) :
    Tendsto (sectorDefect G s) atTop (𝓝 0) ↔ GPTraceMomentAt G s :=
  COUNTABLE_DEFECT_TENDSTO_ZERO_IFF (G.traceMoment s) (G.targetTraceMoment s)

def threeSectorDefect (G : GPTraceMomentData) (r : ℕ) : ℝ :=
  sectorDefect G .zeroLine r + sectorDefect G .affineCorrelation r +
    sectorDefect G .goldbachReflection r

private theorem sectorDefect_nonneg (G : GPTraceMomentData) (s : MasterSector) (r : ℕ) :
    0 ≤ sectorDefect G s r :=
  countableDefect_nonneg (G.traceMoment s) (G.targetTraceMoment s) r

private theorem tendsto_zero_of_nonneg_le (f g : ℕ → ℝ)
    (hf : ∀ r, 0 ≤ f r) (hfg : ∀ r, f r ≤ g r)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hg) ε hε
  refine ⟨N, ?_⟩
  intro r hr
  have hgn : 0 ≤ g r := (hf r).trans (hfg r)
  have hsmall : g r < ε := by simpa [Real.dist_eq, abs_of_nonneg hgn] using hN r hr
  simpa [Real.dist_eq, abs_of_nonneg (hf r)] using lt_of_le_of_lt (hfg r) hsmall

theorem THREE_SECTOR_DEFECT_IFF_GP (G : GPTraceMomentData) :
    Tendsto (threeSectorDefect G) atTop (𝓝 0) ↔
      GPTraceMomentAt G .zeroLine ∧
      GPTraceMomentAt G .affineCorrelation ∧
      GPTraceMomentAt G .goldbachReflection := by
  constructor
  · intro h
    have hZ : Tendsto (sectorDefect G .zeroLine) atTop (𝓝 0) := by
      apply tendsto_zero_of_nonneg_le _ (threeSectorDefect G)
        (sectorDefect_nonneg G .zeroLine) _ h
      intro r
      unfold threeSectorDefect
      linarith [sectorDefect_nonneg G .affineCorrelation r,
        sectorDefect_nonneg G .goldbachReflection r]
    have hA : Tendsto (sectorDefect G .affineCorrelation) atTop (𝓝 0) := by
      apply tendsto_zero_of_nonneg_le _ (threeSectorDefect G)
        (sectorDefect_nonneg G .affineCorrelation) _ h
      intro r
      unfold threeSectorDefect
      linarith [sectorDefect_nonneg G .zeroLine r,
        sectorDefect_nonneg G .goldbachReflection r]
    have hG : Tendsto (sectorDefect G .goldbachReflection) atTop (𝓝 0) := by
      apply tendsto_zero_of_nonneg_le _ (threeSectorDefect G)
        (sectorDefect_nonneg G .goldbachReflection) _ h
      intro r
      unfold threeSectorDefect
      linarith [sectorDefect_nonneg G .zeroLine r,
        sectorDefect_nonneg G .affineCorrelation r]
    exact ⟨(SECTOR_DEFECT_IFF_GP G .zeroLine).mp hZ,
      (SECTOR_DEFECT_IFF_GP G .affineCorrelation).mp hA,
      (SECTOR_DEFECT_IFF_GP G .goldbachReflection).mp hG⟩
  · rintro ⟨hZ, hA, hG⟩
    have hz := (SECTOR_DEFECT_IFF_GP G .zeroLine).mpr hZ
    have ha := (SECTOR_DEFECT_IFF_GP G .affineCorrelation).mpr hA
    have hg := (SECTOR_DEFECT_IFF_GP G .goldbachReflection).mpr hG
    simpa [threeSectorDefect] using (hz.add ha).add hg

theorem MASTER_AHVR_IFF_SINGLE_DEFECT_LIMIT
    (U : UniversalCompletedLFamily) (AX : MinimalAXInputs)
    (P : ExplicitAHVRGPProviders U)
    (S : AffinePrimePowerStrippingProvider) :
    MASTER_FORMULATION_AHVR_MINIMAL U AX ↔
      Tendsto (threeSectorDefect (gpTraceDataOfHausdorff
        (canonicalAllSectorHausdorffData U AX P))) atTop (𝓝 0) := by
  exact (MASTER_AHVR_IFF_THREE_SECTOR_GP U AX P S).trans
    (THREE_SECTOR_DEFECT_IFF_GP _).symm

end MasterPackage.ScalarDefectEdges_uncompiled
