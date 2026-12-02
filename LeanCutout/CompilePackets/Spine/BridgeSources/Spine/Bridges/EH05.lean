import Spine.Bridges.EH04
import Spine.Bridges.DU02

/-! # EH05 · GGH_EHRENFEST_OSGOOD_BRANCH_EQUIVALENCE

Scope. Assume the fixed-horizon native readout, small-ball admission, openness, bounded-layer
continuation, EH01–EH04, and local C¹ dependence on admitted data in the ambient smooth
topology. AB63 asks for finite locally bounded K on all nonzero smooth data dominating
D(a)=[−Dq(a)[a]]₊/φ(q(a)) at admitted a.

Registered identity. (∃ ambient locally bounded K satisfying AB63) ⇔ D_T=S ⇔ F_acc=∅ at the
registered fixed context.

Proof status in the dossier. Derived on the registered inputs. The compactness lemma bounds an
already locally bounded majorant along each segment. The existence of such an independently
proved majorant, or one missing datum producing divergence, remains open.

Dossier: endpoints/subspines/EH05.md
-/

namespace AttackOnStokes.Bridges.EH05

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A : Type*) where
  admitted : Set A
  accessible : Set A
  punctured : Set A
  locallyBoundedOn : (A → ℝ) → Set A → Prop
  radialDerivative : A → ℝ
  charge : A → ℝ
  weight : ℝ → ℝ

variable {A : Type*} (ctx : Context A)

/-- A locally bounded ambient majorant excludes a first missing point. Inputs: IsCompact.image_auto. -/
def step1 : Prop :=
  (∃ K : A → ℝ, ctx.locallyBoundedOn K ctx.punctured ∧ ∀ a ∈ ctx.admitted ∩ ctx.punctured, max 0
    (-ctx.radialDerivative a) / ctx.weight (ctx.charge a) ≤ K a) → ctx.accessible = ∅

/-- Coverage gives a local majorant with the stated quantifiers. -/
def step2 : Prop :=
  ctx.admitted = Set.univ → ∃ K : A → ℝ, ctx.locallyBoundedOn K ctx.punctured ∧ ∀ a ∈ ctx.admitted ∩
    ctx.punctured, max 0 (-ctx.radialDerivative a) / ctx.weight (ctx.charge a) ≤ K a

/-- Identify the two branches. Inputs: S1, S2. -/
def step3 : Prop :=
  ((∃ K : A → ℝ, ctx.locallyBoundedOn K ctx.punctured ∧ ∀ a ∈ ctx.admitted ∩ ctx.punctured, max 0
    (-ctx.radialDerivative a) / ctx.weight (ctx.charge a) ≤ K a) ↔ ctx.admitted = Set.univ) ∧
    (ctx.admitted = Set.univ ↔ ctx.accessible = ∅)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step3 ctx

open Set Filter

/-- Local boundedness in the topology of the punctured ambient data space. -/
def locallyBounded {E : Type*} [TopologicalSpace E] (K : E → ℝ) (P : Set E) : Prop :=
  ∀ x ∈ P, ∃ M : ℝ, ∀ᶠ y in 𝓝[P] x, |K y| ≤ M

private theorem compactMajorant {E : Type*} [TopologicalSpace E] {P C : Set E}
    {K : E → ℝ} (hK : locallyBounded K P) (hC : IsCompact C) (hP : C ⊆ P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ C, K x ≤ B := by
  classical
  choose B hB using fun x (hx : x ∈ C) => hK x (hP hx)
  obtain ⟨s,hs⟩ := hC.elim_nhdsWithin_subcover' (fun x hx => {y | |K y| ≤ B x hx})
    (fun x hx => (hB x hx).filter_mono (nhdsWithin_mono x hP))
  refine ⟨∑ z ∈ s, |B z.1 z.2|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hzs,hzx⟩ := mem_iUnion.mp hz
  exact (le_abs_self _).trans ((show |K x| ≤ B z.1 z.2 from hzx).trans
    ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (B j.1 j.2)) hzs)))

section Ambient
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- Log-amplitude derivative evaluated at this datum, with its ray parameter reset to zero. -/
noncomputable def radialDerivative (q : E → ℝ) (a : E) : ℝ :=
  deriv (fun s : ℝ => q (Real.exp s • a)) 0

noncomputable def ambientContext (D : Set E) (q : E → ℝ) (φ : ℝ → ℝ) : Context E where
  admitted := D
  accessible := DU02.accessibleEnds D
  punctured := {0}ᶜ
  locallyBoundedOn := locallyBounded
  radialDerivative := radialDerivative q
  charge := q
  weight := φ

omit [AddCommGroup E] [Module ℝ E] [ContinuousSMul ℝ E] in
/-- On a compact range of positive charges, the band weight stays bounded
away from zero. Continuity of the radial derivative makes the positive-part
rate itself locally bounded when the full punctured domain is admitted. -/
private theorem rateLocallyBounded (q d : E → ℝ) (φ : ℝ → ℝ) (P : Set E)
    (hq : ContinuousOn q P) (hd : ContinuousOn d P) (pos : ∀ a ∈ P, 0 < q a)
    (weight : ∀ l h : ℝ, 0 < l → ∃ k > 0, ∀ r ∈ Icc l h, k ≤ φ r) :
    locallyBounded (fun a => max 0 (-d a) / φ (q a)) P := by
  intro a ha
  have hp := pos a ha
  obtain ⟨k,hk,hφ⟩ := weight (q a / 2) (q a + 1) (half_pos hp)
  have lo : ∀ᶠ y in 𝓝[P] a, d a - 1 < d y := (hd a ha) (Ioi_mem_nhds (sub_one_lt _))
  have num : ∀ᶠ y in 𝓝[P] a, max 0 (-d y) < max 0 (-d a) + 1 := by
    filter_upwards [lo] with y hy
    exact max_lt ((le_max_left ..).trans_lt (lt_add_one _)) (by linarith [le_max_right 0 (-d a)])
  have small : ∀ᶠ y in 𝓝[P] a, q a / 2 < q y := (hq a ha) (Ioi_mem_nhds (half_lt_self hp))
  have large : ∀ᶠ y in 𝓝[P] a, q y < q a + 1 := (hq a ha) (Iio_mem_nhds (lt_add_one _))
  refine ⟨(max 0 (-d a) + 1) / k, ?_⟩
  filter_upwards [small,large,num] with y hlo hhi hn
  have hy := hφ (q y) ⟨hlo.le,hhi.le⟩
  change |max 0 (-d y) / φ (q y)| ≤ _
  rw [abs_of_nonneg (div_nonneg (le_max_left ..) (hk.le.trans hy))]
  exact div_le_div₀ ((le_max_left ..).trans (lt_add_one _).le) hn.le hk hy

/-- Apply the endpoint flux law on the actual first missing radial component.
The compact path includes the endpoint, so only an ambient majorant suffices. -/
theorem ofEndpointFlux (D : Set E) (ho : IsOpen D) (hz : 0 ∈ D)
    (q : E → ℝ) (φ : ℝ → ℝ)
    (hq : ContinuousOn q (D ∩ {0}ᶜ)) (hd : ContinuousOn (radialDerivative q) (D ∩ {0}ᶜ))
    (pos : ∀ a ∈ D ∩ {0}ᶜ, 0 < q a)
    (weight : ∀ l h : ℝ, 0 < l → ∃ k > 0, ∀ r ∈ Icc l h, k ≤ φ r)
    (flux : ∀ (a : E) (b : ℝ), a ≠ 0 →
      (∀ s < b, connectedComponentIn {r : ℝ | Real.exp r • a ∈ D} s = Iio b) →
      let f := fun t : ℝ => -radialDerivative q (Real.exp t • a) / φ (q (Real.exp t • a))
      (∀ c ∈ Ico (b-1) b, IntervalIntegrable f volume (b-1) c) ∧
        Tendsto (fun c => ∫ t in (b-1)..c, f t) (𝓝[<] b) atTop) :
    conclusion (ambientContext D q φ) := by
  refine ⟨⟨?_, ?_⟩, DU02.coverage_iff_empty D ho hz⟩
  · rintro ⟨K,hK,major⟩
    apply Set.eq_univ_of_forall
    intro a
    by_contra miss
    have hn : a ≠ 0 := fun h => miss (h ▸ hz)
    obtain ⟨r, hr, before, _, hend⟩ := DU01.firstMissingOnRay D ho hz a hn miss
    let b := Real.log r
    let path := fun t : ℝ => Real.exp t • a
    have pathCont : Continuous path := Real.continuous_exp.smul continuous_const
    have nz (t : ℝ) : path t ≠ 0 := smul_ne_zero (Real.exp_ne_zero _) hn
    have onPath (t : ℝ) (ht : t < b) : path t ∈ D :=
      before _ ⟨(Real.exp_pos _).le, (Real.lt_log_iff_exp_lt hr.1).mp ht⟩
    have subset : path '' Icc (b-1) b ⊆ ({0}ᶜ : Set E) := by
      rintro x ⟨t,_,rfl⟩
      exact nz t
    obtain ⟨B,hB,bound⟩ := compactMajorant hK (isCompact_Icc.image pathCont) subset
    let f := fun t : ℝ => -radialDerivative q (path t) / φ (q (path t))
    obtain ⟨hfi,diverges⟩ := flux a b hn hend
    have high : ∀ᶠ u in 𝓝[<] b, B < ∫ t in (b-1)..u, f t := diverges.eventually_gt_atTop B
    have past : ∀ᶠ u in 𝓝[<] b, b-1 < u := nhdsWithin_le_nhds (Ioi_mem_nhds (sub_one_lt b))
    obtain ⟨u,hu,hlo,hhi⟩ := (high.and (past.and self_mem_nhdsWithin)).exists
    have mono : ∀ t ∈ Icc (b-1) u, f t ≤ B := by
      intro t ht
      have htb := ht.2.trans_lt hhi
      have member : path t ∈ D ∩ ({0}ᶜ : Set E) := ⟨onPath t htb,nz t⟩
      have hpos := pos _ member
      obtain ⟨k,hk,hkφ⟩ := weight (q (path t)) (q (path t)) hpos
      have hw : 0 ≤ φ (q (path t)) := hk.le.trans (hkφ _ ⟨le_rfl,le_rfl⟩)
      exact (div_le_div_of_nonneg_right (le_max_right ..) hw).trans ((major _ member).trans
        (bound _ ⟨t,⟨ht.1,htb.le⟩,rfl⟩))
    have cap := intervalIntegral.integral_mono_on hlo.le (hfi u ⟨hlo.le,hhi⟩)
      (intervalIntegrable_const (c := B)) mono
    rw [intervalIntegral.integral_const, smul_eq_mul] at cap
    exact (not_lt_of_ge (cap.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hhi.le) hB]))) hu
  · intro full
    change D = univ at full
    subst D
    simp only [univ_inter] at hq hd pos
    refine ⟨fun a => max 0 (-radialDerivative q a) / φ (q a), ?_, fun _ _ => le_rfl⟩
    exact rateLocallyBounded q (radialDerivative q) φ _ hq hd pos weight

end Ambient

end

end AttackOnStokes.Bridges.EH05
