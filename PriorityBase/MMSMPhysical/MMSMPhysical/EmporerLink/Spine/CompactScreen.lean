import MMSMPhysical.EmporerLink.Spine.Separation
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! Compact localization of the original law. The common penalty depends
only on the law and the chosen tolerance. No evolution appears in it. -/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MMSMPhysical.EmporerLink

variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {n N : ℕ} {F : Flow i ν}

abbrev Precision := {ε : ℝ≥0∞ // 0 < ε}

def core (L : FixedLaw (Data i)) (ε : Precision) : Set (Data i) :=
  Classical.choose (native_tight L ε.val ε.property)

theorem core_spec (L : FixedLaw (Data i)) (ε : Precision) :
    IsCompact (core L ε) ∧ MeasurableSet (core L ε) ∧ L.μ (core L ε)ᶜ < ε.val :=
  Classical.choose_spec (native_tight L ε.val ε.property)

def penalty (L : FixedLaw (Data i)) (ε : Precision) : Data i → ℝ :=
  (core L ε)ᶜ.indicator (fun _ => 2)

theorem penalty_zero (L : FixedLaw (Data i)) (ε : Precision) {a : Data i}
    (ha : a ∈ core L ε) : penalty L ε a = 0 :=
  Set.indicator_of_notMem (notMem_compl_iff.mpr ha) _

theorem penalty_full (L : FixedLaw (Data i)) (ε : Precision) {a : Data i}
    (ha : a ∉ core L ε) : penalty L ε a = 2 :=
  Set.indicator_of_mem (show a ∈ (core L ε)ᶜ from ha) _

theorem penalty_integral (L : FixedLaw (Data i)) (ε : Precision) :
    (∫⁻ a, ENNReal.ofReal (penalty L ε a) ∂L.μ) = 2 * L.μ (core L ε)ᶜ := by
  have he : (fun a => ENNReal.ofReal (penalty L ε a)) =
      (core L ε)ᶜ.indicator (fun _ => (2 : ℝ≥0∞)) := by
    funext a
    by_cases ha : a ∈ core L ε
    · rw [penalty_zero L ε ha, ENNReal.ofReal_zero,
        Set.indicator_of_notMem (notMem_compl_iff.mpr ha)]
    · rw [penalty_full L ε ha, Set.indicator_of_mem (show a ∈ (core L ε)ᶜ from ha)]
      norm_num
  rw [he, lintegral_indicator_const (core_spec L ε).2.1.compl]

namespace Probes

/-- Only the width, center list and accuracy vary. Every off-core point
pays a fixed penalty, even if it happens to be a smooth survivor. -/
structure Test (B : Probes i) (L : FixedLaw (Data i))
    (ν : MMSM.RealViscosity) (n N : ℕ) where
  accuracy : Precision
  count : ℕ
  center : Fin count → Data i
  safe : ∀ a ∈ core L accuracy, ∀ j,
    squaredDistance (B.observe N a) (B.observe N (center j)) < 2 →
    ExtendsPast i ν n a

variable {B : Probes i} {L : FixedLaw (Data i)}

def Test.screen (T : Test B L ν n N) : Screen i ν n where
  dim := N
  count := T.count
  observe := B.observe N
  center j := B.observe N (T.center j)
  radiusSq _ := 2
  tail := penalty L T.accuracy
  tail_nonneg := by
    intro a
    by_cases ha : a ∈ core L T.accuracy
    · simp [penalty_zero L T.accuracy ha]
    · rw [penalty_full L T.accuracy ha]
      norm_num
  measurable_tail := measurable_const.indicator (core_spec L T.accuracy).2.1.compl
  margin := 1
  positive := zero_lt_one
  sound := by
    intro a j h
    change squaredDistance (B.observe N a) (B.observe N (T.center j)) +
      penalty L T.accuracy a < 2 at h
    by_cases ha : a ∈ core L T.accuracy
    · rw [penalty_zero L T.accuracy ha, add_zero] at h
      exact T.safe a ha j h
    · rw [penalty_full L T.accuracy ha] at h
      have hd : 0 ≤ squaredDistance (B.observe N a) (B.observe N (T.center j)) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact False.elim ((not_lt_of_ge (le_add_of_nonneg_left hd)) h)

theorem Test.upper_eq (T : Test B L ν n N) :
    T.screen.upper L = L.μ (T.screen.observe ⁻¹' T.screen.missed) +
      2 * L.μ (core L T.accuracy)ᶜ := by
  unfold Screen.upper
  rw [Measure.map_apply T.screen.observe.continuous.measurable T.screen.measurable_missed]
  change _ + (∫⁻ a, ENNReal.ofReal (penalty L T.accuracy a) ∂L.μ) /
      ENNReal.ofReal 1 = _
  rw [penalty_integral, ENNReal.ofReal_one, div_one]

/-- Every compact subfamily of the open physical event is detected by
some finite center list at every sufficiently large observation width. -/
theorem detect (B : Probes i) (L : FixedLaw (Data i)) (G : Graphs F)
    (n : ℕ) (ε : Precision) {C : Set (Data i)} (hC : IsCompact C)
    (hsub : C ⊆ F.evolution.survives n) :
    ∀ᶠ N in atTop, ∃ T : Test B L ν n N, T.accuracy = ε ∧
      T.screen.observe ⁻¹' T.screen.missed ⊆ Cᶜ := by
  let U := F.evolution.survives n
  have hd : ∀ a ∈ core L ε \ U, ∀ b ∈ C, a ≠ b := by
    intro a ha b hb he
    subst b
    exact ha.2 (hsub hb)
  have hc := (core_spec L ε).1.diff (G.open_survival n)
  filter_upwards [B.separate_compacts hC hc hd] with N hsep
  obtain ⟨m,c,hcvr⟩ := B.centers N hC
  have hsafe (a : Data i) (ha : a ∈ core L ε) (j : Fin m)
      (h : squaredDistance (B.observe N a) (B.observe N (c j).val) < 2) :
      ExtendsPast i ν n a := by
    have hu : a ∈ F.evolution.survives n := by
      by_contra hn
      exact (not_lt_of_ge h.le) (hsep a ⟨ha,hn⟩ _ (c j).property)
    obtain ⟨v,hv,_⟩ := (G.calibration n).2 a hu
    exact (G.calibration n).1 a v hv
  let T : Test B L ν n N := ⟨ε,m,fun j => (c j).val,hsafe⟩
  refine ⟨T, rfl, ?_⟩
  intro a hm ha
  obtain ⟨j,hj⟩ := hcvr a ha
  have hfail : 2 ≤ squaredDistance (B.observe N a) (B.observe N (c j).val) + 1 := hm j
  linarith

end Probes
end MMSMPhysical.EmporerLink
end
