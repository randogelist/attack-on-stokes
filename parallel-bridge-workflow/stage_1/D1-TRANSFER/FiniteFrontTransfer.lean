import ModifiedNSE.AllDimensions
import ModifiedNSE.PhysicalLowDimensions
import Mathlib.Algebra.Module.ZLattice.Basic

namespace ModifiedNSE.AllDimensions

open scoped ENNReal

/-- A native Euclidean front that ends in finite time. Positivity is part of the front. -/
def FiniteWholeSpaceFront (d : Nat) (ν : ℝ) : Prop :=
  ∃ (a : Euclidean.Datum d) (u : Euclidean.Velocity d) (p : Euclidean.Pressure d)
    (τ : ℝ≥0∞), Euclidean.MaximalFront ν a u p τ ∧ τ ≠ ⊤

/-- A native periodic front that ends in finite time. Positivity is part of the front. -/
def FinitePeriodicFront (d : Nat) (ν : ℝ) : Prop :=
  ∃ (a : PeriodicDatum d) (u : Physical.Velocity d) (p : Periodic.Pressure d)
    (τ : ℝ≥0∞), Periodic.MaximalFront ν a.val u p τ ∧ τ ≠ ⊤

theorem not_nseA_iff_finiteWholeSpaceFront {d : Nat} {ν : ℝ}
    (existsFront : ∀ a : Euclidean.Datum d,
      ∃ (u : Euclidean.Velocity d) (p : Euclidean.Pressure d) (τ : ℝ≥0∞),
        Euclidean.MaximalFront ν a u p τ) :
    ¬ NSE_A d ν ↔ FiniteWholeSpaceFront d ν := by
  classical
  constructor
  · intro hn
    obtain ⟨a, ha⟩ := not_forall.mp (show ¬ ∀ a : Euclidean.Datum d,
      Euclidean.Regular ν a from hn)
    obtain ⟨u, p, τ, front⟩ := existsFront a
    exact ⟨a, u, p, τ, front, fun ht => ha ((Euclidean.regular_iff_top front).mpr ht)⟩
  · rintro ⟨a, u, p, τ, front, hfinite⟩ hA
    exact hfinite ((Euclidean.regular_iff_top front).mp (hA a))

theorem not_nseB_iff_finitePeriodicFront {d : Nat} {ν : ℝ}
    (existsFront : ∀ a : PeriodicDatum d,
      ∃ (u : Physical.Velocity d) (p : Periodic.Pressure d) (τ : ℝ≥0∞),
        Periodic.MaximalFront ν a.val u p τ) :
    ¬ NSE_B d ν ↔ FinitePeriodicFront d ν := by
  classical
  constructor
  · intro hn
    obtain ⟨a, ha⟩ := not_forall.mp (show ¬ ∀ a : PeriodicDatum d,
      Periodic.Regular ν a.val from hn)
    obtain ⟨u, p, τ, front⟩ := existsFront a
    exact ⟨a, u, p, τ, front,
      fun ht => ha ((Periodic.regular_iff_lifetime_top front).mpr ht)⟩
  · rintro ⟨a, u, p, τ, front, hfinite⟩ hB
    exact hfinite ((Periodic.regular_iff_lifetime_top front).mp (hB a))

/-- The physical transfer reduction needs per-datum maximal fronts. -/
theorem nse_equivalence_iff_finite_front_transfer {d : Nat} {ν : ℝ}
    (wholeFront : ∀ a : Euclidean.Datum d,
      ∃ (u : Euclidean.Velocity d) (p : Euclidean.Pressure d) (τ : ℝ≥0∞),
        Euclidean.MaximalFront ν a u p τ)
    (periodicFront : ∀ a : PeriodicDatum d,
      ∃ (u : Physical.Velocity d) (p : Periodic.Pressure d) (τ : ℝ≥0∞),
        Periodic.MaximalFront ν a.val u p τ) :
    (NSE_A d ν ↔ NSE_B d ν) ↔
      (FiniteWholeSpaceFront d ν ↔ FinitePeriodicFront d ν) := by
  classical
  have ha := not_nseA_iff_finiteWholeSpaceFront wholeFront
  have hb := not_nseB_iff_finitePeriodicFront periodicFront
  constructor
  · intro h
    exact ha.symm.trans ((not_congr h).trans hb)
  · intro h
    have hn := ha.trans (h.trans hb.symm)
    exact ⟨fun hA => Classical.byContradiction fun hnB => (hn.mpr hnB) hA,
      fun hB => Classical.byContradiction fun hnA => (hn.mp hnA) hB⟩

#print axioms nse_equivalence_iff_finite_front_transfer

open ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

private abbrev X (d : ℕ) := Euclidean.Space d

/-- A nonzero continuous periodic lift has infinite whole-space kinetic energy. -/
theorem periodic_lift_energy_top {d : ℕ} (hd : 0 < d) {b : Physical.Field d}
    (hc : Continuous (fun x : X d => b (Periodic.quotientPoint x)))
    (hb : b ≠ 0) :
    (∫⁻ x : X d, ENNReal.ofReal (‖b (Periodic.quotientPoint x)‖^2)) = ⊤ := by
  classical
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let L := Submodule.span ℤ (Set.range e)
  let i : Fin d := ⟨0,hd⟩
  let emb (z : ℤ) : L := ⟨z • e i, L.smul_mem z (Submodule.subset_span ⟨i,rfl⟩)⟩
  have : VAddInvariantMeasure L (X d) volume :=
    ⟨fun g s _ => measure_preimage_add volume (g : X d) s⟩
  have : Infinite L := Infinite.of_injective emb (by
    intro m n h
    have := congrArg (fun v : L => e.repr (v : X d) i) h
    simpa [emb] using this)
  let F (x : X d) := ENNReal.ofReal (‖b (Periodic.quotientPoint x)‖^2)
  have periodic (g : L) (x : X d) : F (g +ᵥ x) = F x := by
    suffices he : Periodic.quotientPoint (g +ᵥ x) = Periodic.quotientPoint x by simp [F,he]
    ext j
    obtain ⟨n,hn⟩ := (e.mem_span_iff_repr_mem ℤ _).mp g.property j
    have hn' : (n : ℝ) = (g : X d) j := by simpa [e] using hn
    change ((((g : X d) j + x j : ℝ) : AddCircle (1:ℝ))) = _
    rw [← hn',AddCircle.coe_add]
    have hz : ((n : ℝ) : AddCircle (1:ℝ)) = 0 := by
      simpa only [zsmul_eq_mul, mul_one] using
        (AddCircle.coe_zsmul (p := (1:ℝ)) (n := n) (x := (1:ℝ))).trans (by rw [AddCircle.coe_period, smul_zero])
    rw [hz,zero_add]
    rfl
  let c := ∫⁻ x in ZSpan.fundamentalDomain e, F x
  have decomposition : ∫⁻ x, F x = ∑' _ : L, c := by
    have hh := (ZSpan.isAddFundamentalDomain e volume).lintegral_eq_tsum'' F
    exact hh.trans (tsum_congr fun g => setLIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet e)
      (fun x _ => periodic g x))
  have cpos : c ≠ 0 := by
    intro hz
    have zint : ∫⁻ x, F x = 0 := by simpa [hz] using decomposition
    have fc : Continuous F := ENNReal.continuous_ofReal.comp (hc.norm.pow 2)
    have all := Measure.eq_of_ae_eq ((lintegral_eq_zero_iff fc.measurable).mp zint) fc continuous_const
    apply hb
    funext y
    choose v hv using fun j : Fin d => QuotientAddGroup.mk_surjective (y j)
    let x : X d := WithLp.toLp 2 v
    have lift : Periodic.quotientPoint x = y := funext hv
    have hx := congrFun all x
    change ENNReal.ofReal (‖b (Periodic.quotientPoint x)‖^2) = 0 at hx
    rw [lift,ENNReal.ofReal_eq_zero] at hx
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (b y)]
  exact decomposition.trans (ENNReal.tsum_const_eq_top_of_ne_zero cpos)

/-- Even pointwise convergence to a nonzero admissible periodic field forces
the full-space initial energies of the native Schwartz data to diverge. -/
theorem localized_initial_energies_tendsto_top {d : ℕ} (hd : 0 < d)
    (b : PeriodicDatum d) (hb : b.val ≠ 0) (a : ℕ → Euclidean.Datum d)
    (loc : ∀ x : X d, Tendsto (fun n => (a n).value x) atTop (𝓝 (b.val (Periodic.quotientPoint x)))) :
    Tendsto (fun n => ∫⁻ x : X d, ENNReal.ofReal (‖(a n).value x‖^2)) atTop (𝓝 ⊤) := by
  let F (n : ℕ) (x : X d) := ENNReal.ofReal (‖(a n).value x‖^2)
  have meas (n : ℕ) : Measurable (F n) :=
    (ENNReal.continuous_ofReal.comp ((a n).value.continuous.norm.pow 2)).measurable
  have atPoint (x : X d) : Tendsto (fun n => F n x) atTop
      (𝓝 (ENNReal.ofReal (‖b.val (Periodic.quotientPoint x)‖^2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((loc x).norm).pow 2)
  apply tendsto_of_le_liminf_of_limsup_le _ le_top
  calc
    ⊤ = ∫⁻ x : X d, ENNReal.ofReal (‖b.val (Periodic.quotientPoint x)‖^2) :=
      (periodic_lift_energy_top hd b.property.1.continuous hb).symm
    _ = ∫⁻ x, liminf (fun n => F n x) atTop :=
      lintegral_congr_ae (Eventually.of_forall fun x => (atPoint x).liminf_eq.symm)
    _ ≤ _ := lintegral_liminf_le meas

#print axioms periodic_lift_energy_top
#print axioms localized_initial_energies_tendsto_top

/-- For any finite native periodic front, a sequence of global Euclidean
solutions localized back to its initial datum must use diverging energy caps.
This already follows from the solution trace at time zero. -/
theorem finite_periodic_front_forces_localized_energy_escape {d : ℕ} {ν : ℝ}
    {b : PeriodicDatum d} {v : Physical.Velocity d} {q : Periodic.Pressure d} {τ : ℝ≥0∞}
    (front : Periodic.MaximalFront ν b.val v q τ) (finite : τ ≠ ⊤)
    (a : ℕ → Euclidean.Datum d) {u : ℕ → Euclidean.Velocity d}
    {p : ℕ → Euclidean.Pressure d} (sol : ∀ n, Euclidean.Evolution ν (a n) (u n) (p n) ⊤)
    (loc : ∀ x : X d, Tendsto (fun n => (a n).value x) atTop (𝓝 (b.val (Periodic.quotientPoint x))))
    (B : ℕ → ℝ≥0) (cap : ∀ n t, Euclidean.Active ⊤ t →
      (∫⁻ x : X d, ENNReal.ofReal (‖u n t x‖^2)) ≤ (B n : ℝ≥0∞)) :
    Tendsto (fun n => (B n : ℝ≥0∞)) atTop (𝓝 ⊤) := by
  have hb : b.val ≠ 0 := by
    intro hz
    exact finite ((Periodic.regular_iff_lifetime_top front).mp (hz ▸ Periodic.regular_zero d ν))
  have hd : 0 < d := by
    by_contra! h
    obtain rfl : d = 0 := by omega
    apply hb
    funext y
    exact PiLp.ext (fun j => Fin.elim0 j)
  apply tendsto_nhds_top_mono' (localized_initial_energies_tendsto_top hd b hb a loc)
  intro n
  have h := cap n 0 (by simp [Euclidean.Active])
  simpa only [(sol n).initial] using h

#print axioms finite_periodic_front_forces_localized_energy_escape

end ModifiedNSE.AllDimensions
