import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FunProp

namespace AttackOnStokes.Bridges.GraphReadout

open Set
open scoped ContDiff
variable {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- On each closed nontrivial time interval the ordinary projected PDE
is an ODE with a finite Sobolev loss. Its derivatives bootstrap to every
order at all levels, including one-sided derivatives at both endpoints. -/
theorem timeBootstrap {s T : ℝ} (hsT : s < T) (state : ∀ i, ℝ → E i)
    (loss : ℕ) (rhs : ∀ i, E (i + loss) → E i) (smoothRhs : ∀ i, ContDiff ℝ ∞ (rhs i))
    (continuousState : ∀ i, ContinuousOn (state i) (Icc s T))
    (equation : ∀ i t, t ∈ Icc s T → HasDerivWithinAt (state i) (rhs i (state (i+loss) t)) (Icc s T) t) :
    ∀ i, ContDiffOn ℝ ∞ (state i) (Icc s T) := by
  have uniq := uniqueDiffOn_Icc hsT
  have induct (n : ℕ) : ∀ i, ContDiffOn ℝ n (state i) (Icc s T) := by
    induction n with
    | zero => intro i; exact contDiffOn_zero.mpr (continuousState i)
    | succ n ih =>
      intro i
      rw [Nat.cast_succ]; apply (contDiffOn_succ_iff_derivWithin uniq).mpr
      refine ⟨fun t ht => (equation _ _ ht).differentiableWithinAt,by simp,?_⟩
      apply ((contDiff_infty.mp (smoothRhs i)) n).comp_contDiffOn (ih (i+loss)) |>.congr
      intro t ht
      exact (equation i t ht).derivWithin (uniq t ht)
  intro i
  exact contDiffOn_infty.mpr (fun n => induct n i)

/-- Synthesize the same velocity jointly in space and time. Each order
may use its own high Sobolev evaluation map and its own loss. -/
theorem jointReadout {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (I : Set ℝ)
    (state : ∀ i, ℝ → E i) (smooth : ∀ i, ContDiffOn ℝ ∞ (state i) I)
    (velocity : ℝ → P → Y) (order : ℕ → ℕ)
    (eval : ∀ n : ℕ, P → E (order n) →L[ℝ] Y) (hEval : ∀ n : ℕ, ContDiff ℝ n (eval n))
    (same : ∀ n t, t ∈ I → ∀ x, eval n x (state (order n) t) = velocity t x) :
    ContDiffOn ℝ ∞ (fun z : ℝ × P => velocity z.1 z.2) (I ×ˢ univ) := by
  apply contDiffOn_infty.mpr
  intro n
  have hE := ((hEval n).comp contDiff_snd).contDiffOn (s := I ×ˢ (univ : Set P))
  have hs := ((contDiffOn_infty.mp (smooth (order n))) n).comp contDiff_fst.contDiffOn
      (show MapsTo Prod.fst (I ×ˢ (univ : Set P)) I from fun _ h => h.1)
  exact (hE.clm_apply hs).congr (fun z hz => (same n z.1 hz.1 z.2).symm)

/-- Iterating the positive-time gain requires only finitely many restarts
for a specified order and stays strictly inside the physical lifetime. -/
theorem positiveTimeOrders {T : ℝ} (regular : ℕ → ℝ → Prop)
    (base : regular 0 0)
    (gain : ∀ n s δ, 0 ≤ s → s < δ → δ ≤ T → regular n s → ∃ t ∈ Ioo s δ, regular (n+1) t)
    (restrict : ∀ n s δ, 0 ≤ s → s ≤ δ → δ ≤ T → regular n s → regular n δ) :
    ∀ n δ, 0 < δ → δ ≤ T → regular n δ := by
  intro n
  induction n with
  | zero => intro δ hδ hδT; exact restrict 0 0 δ le_rfl hδ.le hδT base
  | succ n ih =>
    intro δ hδ hδT
    obtain ⟨r,hr,hδr⟩ := exists_between hδ
    obtain ⟨s,hs,hh⟩ := gain n r δ hr.le hδr hδT (ih r hr (hδr.le.trans hδT))
    exact restrict (n+1) s δ (hr.le.trans hs.1.le) hs.2.le hδT hh

/-- In a high Sobolev trace the weak equation is an equality of its
time primitive. When the actual residual vanishes, differentiating this
primitive gives the one-sided ODE required by the bootstrap. -/
theorem derivativeOfZeroResidual {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [Zero F] {s T : ℝ} (hsT : s < T) (state rhs : ℝ → H)
    (hstate : ContinuousOn rhs (Icc s T)) (residual : F) (hr : residual = 0)
    (primitive : F → ℝ → H) (zero : ∀ t, primitive 0 t = 0)
    (identity : ∀ t ∈ Icc s T, state t = state s + (∫ τ in s..t, rhs τ) + primitive residual t) :
    ∀ t ∈ Icc s T, HasDerivWithinAt state (rhs t) (Icc s T) t := by
  intro t ht
  have hh : Set.EqOn state (fun y => state s + ∫ z in s..y, rhs z) (Icc s T) := by
    intro x hx
    simpa [hr,zero] using identity x hx
  let c := fun x : ℝ => max s (min x T)
  have hc : Continuous c := by dsimp [c]; fun_prop
  have mem (x : ℝ) : c x ∈ Icc s T := ⟨le_max_left _ _,max_le hsT.le (min_le_right _ _)⟩
  have idc {x : ℝ} (hx : x ∈ Icc s T) : c x = x := by simp [c,min_eq_left hx.2,max_eq_right hx.1]
  have hcont : Continuous (fun x => rhs (c x)) := hstate.comp_continuous hc mem
  have hder := intervalIntegral.integral_hasDerivAt_right (a := s)
    (hcont.intervalIntegrable s t) hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have he : EqOn state (fun y => state s + ∫ z in s..y, rhs (c z)) (Icc s T) := by
    intro x hx
    rw [hh hx]; dsimp
    congr 1
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hx.1] at hz
    exact congrArg rhs (idc ⟨hz.1,hz.2.trans hx.2⟩).symm
  have h := (hder.const_add (state s)).hasDerivWithinAt.congr he (he ht)
  simpa only [idc ht] using h

/-- An actual spacetime L² Sobolev readout yields an L² spatial slice
on every open subinterval of positive length. -/
theorem goodSlice {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.SFinite μ] {s r b T : ℝ} (hsr : s ≤ r) (hrb : r < b) (hbT : b ≤ T)
    {f : ℝ × Ω → H} (hf : MeasureTheory.MemLp f 2 ((MeasureTheory.volume.restrict (Ioc s T)).prod μ)) :
    ∃ t ∈ Ioo r b, MeasureTheory.MemLp (fun ξ => f (t,ξ)) 2 μ := by
  have hh := (MeasureTheory.memLp_two_iff_integrable_sq_norm hf.1).mp hf
  have ha : ∀ᵐ t ∂MeasureTheory.volume.restrict (Ioc s T), MeasureTheory.MemLp (fun ξ => f (t,ξ)) 2 μ := by
    filter_upwards [hh.prod_right_ae,hf.1.prodMk_left] with t hi hm
    exact (MeasureTheory.memLp_two_iff_integrable_sq_norm hm).mpr hi
  apply MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae (μ := MeasureTheory.volume) (s := Ioo r b)
  · rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hrb)).ne'
  · have sub : Ioo r b ⊆ Ioc s T := fun _ hx => ⟨hsr.trans_lt hx.1,hx.2.le.trans hbT⟩
    exact MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono sub le_rfl) ha

end AttackOnStokes.Bridges.GraphReadout
