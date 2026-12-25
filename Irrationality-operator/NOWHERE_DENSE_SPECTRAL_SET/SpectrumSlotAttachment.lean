import NOWHERE_DENSE_SPECTRAL_SET.RemainingBridgeDonors
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! A03 actual uniform separation on late stages. A04 compact occupancy
slots: each integer grid cell records either no point or one point in
its compact closed envelope. No common spectrum hypothesis. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory Set Filter Real VectorFourier
open scoped ENNReal BigOperators Topology FourierTransform

theorem NDS_GL_raw_fourier_continuous {d : ℕ} (B : Set (X d))
    (hm : MeasurableSet B) (hf : volume B ≠ ⊤) :
    Continuous (literatureFourier (volume.restrict B)) := by
  let e := GL_euclideanEquiv d
  let S := e.symm ⁻¹' B
  have hes : MeasurePreserving e.symm volume volume :=
    (NDS_GL_euclidean_volume_preserving d).symm
  have hms : MeasurableSet S := hm.preimage e.symm.measurable
  have hvol : volume S = volume B := by
    change volume (e.symm ⁻¹' B) = volume B
    rw [← hes.map_eq,Measure.map_apply e.symm.measurable hm]
  have hfs : volume S ≠ ⊤ := by rw [hvol]; exact hf
  let w : Y d → ℂ := S.indicator (fun _ => 1)
  have hw : Integrable w volume :=
    (integrable_indicator_iff hms).mpr (integrableOn_const hfs)
  have hcoord : literatureFourier (volume.restrict B) = (𝓕 w) ∘ e := by
    funext t
    exact (NDS_GL_fourier_coordinate B hm t).symm
  let L : Y d →ₗ[ℝ] Y d →ₗ[ℝ] ℝ := innerₗ (Y d)
  have hL : Continuous (fun p : Y d × Y d => L p.1 p.2) := by
    change Continuous (fun p : Y d × Y d => inner ℝ p.1 p.2)
    fun_prop
  have hc : Continuous (𝓕 w) := fourierIntegral_continuous continuous_fourierChar hL hw
  rw [hcoord]
  exact hc.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))

/-- Uniform late separation from actual Fourier change and spectral zeros,
without an extra arithmetic, normalized phase, or separation hypothesis. -/
theorem NDS_GL_late_separation_of_change {d : ℕ}
    (A Λ : ℕ → Set (X d)) (B : Set (X d))
    (hm : ∀ n, MeasurableSet (A n)) (hB : MeasurableSet B)
    (hf : ∀ n, volume (A n ∪ B) ≠ ⊤)
    (hD : Tendsto (fun n => volume.real (GL_change (A n) B)) atTop (𝓝 0))
    (hpB : 0 < volume B) (hsp : ∀ n, spectralPair (A n) (Λ n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n, N ≤ n → GL_separated δ (Λ n) := by
  have hfin : volume B ≠ ⊤ := ne_top_of_le_ne_top (hf 0) (measure_mono subset_union_right)
  have hM : 0 < volume.real B := ENNReal.toReal_pos hpB.ne' hfin
  let F := literatureFourier (volume.restrict B)
  have hc : Continuous F := NDS_GL_raw_fourier_continuous B hB hfin
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := (0 : X d))) (volume.real B/2) (by linarith)
  have hsmall : ∀ᶠ n in atTop, volume.real (GL_change (A n) B) < volume.real B/2 :=
    hD.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  refine ⟨δ,hδ,N,?_⟩
  intro n hn a ha b hb hab
  by_contra! hdist
  have hdist' : dist (a-b) (0 : X d) < δ := by
    simpa [dist_eq_norm] using hdist
  have hnear' := hnear hdist'
  rw [dist_eq_norm] at hnear'
  have hz := NDS_GL_spectral_fourier_zero (hsp n) ha hb hab
  have hbnd := NDS_GL_fourier_change_bound (A n) B (hm n) hB (hf n) (a-b)
  rw [hz,zero_sub,norm_neg] at hbnd
  change ‖F (a-b)‖ ≤ volume.real (GL_change (A n) B) at hbnd
  have ht : ‖F 0‖ ≤ ‖F (a-b)‖ + ‖F (a-b)-F 0‖ := by
    calc
      _ = ‖F (a-b)-(F (a-b)-F 0)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have hzero : F 0 = (volume.real B : ℂ) := NDS_GL_fourier_zero_mass B
  rw [hzero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM] at ht
  rw [hzero] at hnear'
  linarith [hN n hn]

def GL_slotLo {d : ℕ} (r : ℝ) (z : Fin d → ℤ) : X d :=
  fun i => (z i : ℝ)*r
def GL_slotHi {d : ℕ} (r : ℝ) (z : Fin d → ℤ) : X d :=
  fun i => ((z i : ℝ)+1)*r
def GL_slotCell {d : ℕ} (r : ℝ) (z : Fin d → ℤ) : Set (X d) :=
  Set.pi Set.univ (fun i => Ico (GL_slotLo r z i) (GL_slotHi r z i))
def GL_slotClosed {d : ℕ} (r : ℝ) (z : Fin d → ℤ) : Set (X d) :=
  Icc (GL_slotLo r z) (GL_slotHi r z)

def GL_slotIndex {d : ℕ} (r : ℝ) (x : X d) : Fin d → ℤ :=
  fun i => ⌊x i/r⌋

theorem NDS_GL_slotIndex_mem {d : ℕ} (r : ℝ) (hr : 0 < r) (x : X d) :
    x ∈ GL_slotCell r (GL_slotIndex r x) := by
  intro i _
  change (⌊x i/r⌋ : ℝ)*r ≤ x i ∧ x i < ((⌊x i/r⌋ : ℝ)+1)*r
  exact ⟨(le_div_iff₀ hr).mp (Int.floor_le _),
    (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)⟩

theorem NDS_GL_slotCell_subset {d : ℕ} (r : ℝ) (z : Fin d → ℤ) :
    GL_slotCell r z ⊆ GL_slotClosed r z := by
  intro x hx
  exact ⟨fun i => (hx i (mem_univ i)).1,fun i => (hx i (mem_univ i)).2.le⟩

theorem NDS_GL_slotClosed_dist_le {d : ℕ} (r : ℝ) (hr : 0 ≤ r)
    (z : Fin d → ℤ) {x y : X d} (hx : x ∈ GL_slotClosed r z)
    (hy : y ∈ GL_slotClosed r z) : dist x y ≤ r := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg hr]
  intro i
  change ‖x i-y i‖ ≤ r
  have hxa := hx.1 i
  have hxb := hx.2 i
  have hya := hy.1 i
  have hyb := hy.2 i
  have hl : GL_slotHi r z i = GL_slotLo r z i+r := by
    simp [GL_slotHi,GL_slotLo,add_mul]
  rw [hl] at hxb hyb
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith

theorem NDS_GL_slotCell_unique {d : ℕ} {δ : ℝ} {Λ : Set (X d)}
    (hs : GL_separated δ Λ) (r : ℝ) (hr : 0 ≤ r) (hrδ : r < δ)
    (z : Fin d → ℤ) {a b : X d} (ha : a ∈ Λ ∩ GL_slotCell r z)
    (hb : b ∈ Λ ∩ GL_slotCell r z) : a = b := by
  by_contra hne
  exact (not_le_of_gt hrδ) ((hs a ha.1 b hb.1 hne).trans
    (NDS_GL_slotClosed_dist_le r hr z (NDS_GL_slotCell_subset r z ha.2)
      (NDS_GL_slotCell_subset r z hb.2)))

def GL_slotValue {d : ℕ} (r : ℝ) (Λ : Set (X d)) (z : Fin d → ℤ) :
    Unit ⊕ X d := by
  classical
  exact if h : (Λ ∩ GL_slotCell r z).Nonempty then Sum.inr h.choose else Sum.inl ()

def GL_slotCompact {d : ℕ} (r : ℝ) (z : Fin d → ℤ) : Set (Unit ⊕ X d) :=
  {Sum.inl ()} ∪ Sum.inr '' GL_slotClosed r z

theorem NDS_GL_slotCompact_compact {d : ℕ} (r : ℝ) (z : Fin d → ℤ) :
    IsCompact (GL_slotCompact r z) :=
  isCompact_singleton.union (isCompact_Icc.image continuous_inr)

theorem NDS_GL_slotValue_mem {d : ℕ} (r : ℝ) (Λ : Set (X d)) (z : Fin d → ℤ) :
    GL_slotValue r Λ z ∈ GL_slotCompact r z := by
  classical
  unfold GL_slotValue
  split_ifs with h
  · exact Or.inr ⟨h.choose,NDS_GL_slotCell_subset r z h.choose_spec.2,rfl⟩
  · exact Or.inl rfl

/-- Countable extraction on the actual compact coordinate slots. -/
theorem NDS_GL_frequency_slot_subsequence {d : ℕ}
    (r : ℝ) (Λ : ℕ → Set (X d)) :
    ∃ u : (Fin d → ℤ) → Unit ⊕ X d, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ z, u z ∈ GL_slotCompact r z) ∧
      ∀ z, Tendsto (fun n => GL_slotValue r (Λ (φ n)) z) atTop (𝓝 (u z)) :=
  NDS_GL_countable_compact_family_subsequence
    (fun z n => GL_slotValue r (Λ n) z) (GL_slotCompact r)
    (NDS_GL_slotCompact_compact r) (fun z n => NDS_GL_slotValue_mem r (Λ n) z)

#print axioms NDS_GL_raw_fourier_continuous
#print axioms NDS_GL_late_separation_of_change
#print axioms NDS_GL_slotIndex_mem
#print axioms NDS_GL_slotClosed_dist_le
#print axioms NDS_GL_slotCell_unique
#print axioms NDS_GL_frequency_slot_subsequence

end NowhereDenseSpectralNative
