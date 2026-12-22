import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTAtoms
import AHVRPNT

/-! A purely prime-side criterion for a signed finite packet. Each test
is fixed before the cutoff goes to infinity. The margin 1/2 is possible
because an isolated signed mass is integral. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.AHVRPNTTest
open Filter TheEndOfRH LanglandsAssembly AHVRPNTAtoms
open scoped Topology CompactlySupported

abbrev Readout := PrimitiveDirichletFactor → ℕ → C_c(ℝ, ℝ) → ℝ

def sharp : Readout := fun D X f =>
  letI := D.nonzero
  AHVR.PrimeReconstruction.primeStatistic D.character X f

variable {n : ℕ} (D : Fin n → PrimitiveDirichletFactor) (e : Fin n → ℤ)

def Reconstruct (r : Readout) : Prop :=
  ∀ i f, Tendsto (fun X => r (D i) X f) atTop (𝓝 (packetCount (D i) f))

def mass (t : ℝ) : ℤ := ∑ i, e i * (mult (D i) t : ℤ)

def sample (r : Readout) (f : C_c(ℝ, ℝ)) (X : ℕ) : ℝ :=
  ∑ i, (e i : ℝ) * r (D i) X f

def Test (r : Readout) : Prop :=
  ∀ f : C_c(ℝ, ℝ), (∀ x, f x ∈ Set.Icc 0 1) →
    ∃ᶠ X in atTop, -(1:ℝ)/2 < sample D e r f X

theorem sharp_limit (h : AHVR.ArithmeticHilbertVectorResolvent) :
    Reconstruct D sharp := by
  intro i f
  letI := (D i).nonzero
  exact AHVR.zeroCountingMeasure_from_primePowers h (D i).character (D i).primitive f

theorem moments_limit (h : AHVR.ArithmeticHilbertVectorResolvent) :
    Reconstruct D moments :=
  fun i f => moment_limit h (D i) f

theorem signed_limit {r : Readout} (h : Reconstruct D r) (f : C_c(ℝ, ℝ)) :
    Tendsto (sample D e r f) atTop (𝓝 (∑ i, (e i : ℝ) * packetCount (D i) f)) :=
  tendsto_finsetSum Finset.univ fun i _ => (h i f).const_mul _

theorem measure (f : C_c(ℝ, ℝ)) :
    ∑ i, (e i : ℝ) * packetCount (D i) f = ∑' t, (mass D e t : ℝ) * f t := by
  let w := fun i t => (mult (D i) t : ℝ) * f t
  have hw (i) : Summable (w i) := by
    letI := (D i).nonzero
    exact AHVR.PrimeReconstruction.zeroStatistic_summable (D i).character f
  let v := fun i t => (e i : ℝ) * w i t
  have hv (i) : Summable (v i) := (hw i).mul_left _
  calc
    _ = ∑ i, ∑' t, v i t := by
      apply Finset.sum_congr rfl
      intro i _
      exact ((hw i).tsum_mul_left (e i : ℝ)).symm
    _ = ∑' t, ∑ i, v i t :=
      (Summable.tsum_finsetSum (f := v) (s := Finset.univ) (fun i _ => hv i)).symm
    _ = _ := by
      apply tsum_congr
      intro t
      simp [v, w, mass, Finset.sum_mul, mul_assoc]

theorem detect {r : Readout} (h : Reconstruct D r) (t : ℝ) :
    ∃ f : C_c(ℝ, ℝ), (∀ x, f x ∈ Set.Icc 0 1) ∧
      Tendsto (sample D e r f) atTop (𝓝 (mass D e t : ℝ)) := by
  obtain ⟨f,hf,hb⟩ := isolate D t
  refine ⟨f,hb,?_⟩
  have hl := signed_limit D e h f
  simpa only [atom D t hf, mass, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hl

theorem criterion {r : Readout} (h : Reconstruct D r) :
    (∀ t, 0 ≤ mass D e t) ↔ Test D e r := by
  constructor
  · intro hm f hf
    have hl := signed_limit D e h f
    rw [measure D e f] at hl
    have hn : 0 ≤ ∑' t, (mass D e t : ℝ) * f t :=
      tsum_nonneg fun t => mul_nonneg (Int.cast_nonneg.mpr (hm t)) (hf t).1
    exact (hl.eventually (Ioi_mem_nhds (lt_of_lt_of_le (by norm_num : -(1:ℝ)/2 < 0) hn))).frequently
  · intro hp t
    obtain ⟨f,hb,hl⟩ := detect D e h t
    by_contra! hneg
    have hi : mass D e t ≤ -1 := by omega
    have hr : (mass D e t : ℝ) ≤ -1 := by exact_mod_cast hi
    have he := hl.eventually (Iio_mem_nhds (show (mass D e t : ℝ) < -1/2 by linarith))
    obtain ⟨X,hX,hY⟩ := ((hp f hb).and_eventually he).exists
    exact lt_asymm hX hY

#print axioms sharp_limit
#print axioms moments_limit
#print axioms measure
#print axioms detect
#print axioms criterion
end Secondgen.Admission.OddURH.AHVRPNTTest
