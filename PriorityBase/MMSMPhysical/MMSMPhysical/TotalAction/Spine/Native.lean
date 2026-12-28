import MMSMPhysical.WholeThree.main
import MMSMPhysical.TotalAction.Spine.Synthesis

/-!
Physical specialization. The family, lifetime, norm, law and CX are
the existing declarations. No redeclaration of a selected flow or law.
-/
noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion MeasureTheory
open BTierLeanTreeMirror.QUANTUM_EXCLUSION
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Native
open CXCore

abbrev pw := LocalNative.Deterministic.PW.analysis
abbrev selectedLaw := law WholeThree.coupledLaws
abbrev U := profile pw.nativeFlows
abbrev CX01 : Prop := CX_quantum_exclusion Data selectedLaw U

def windows (i : MMSM.Case) (ν : MMSM.RealViscosity) : ActionProfile (Data i) :=
  (U i ν).action ν

def J (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i) : ℝ≥0∞ :=
  total (fun n => windows i ν n a)

def Q (i : MMSM.Case) (ν : MMSM.RealViscosity) (a : Data i) (t : ℝ) : ℝ≥0∞ :=
  (U i ν).criticalNorm a t ^ 4

def finiteSet (i : MMSM.Case) (ν : MMSM.RealViscosity) : Set (Data i) :=
  {a | J i ν a < ⊤}

def escaping (i : MMSM.Case) (ν : MMSM.RealViscosity) : Set (Data i) :=
  {a | duration i ν a = ⊤ ∧ J i ν a = ⊤}

variable (i : MMSM.Case) (ν : MMSM.RealViscosity)

theorem calibrated (a : Data i) :
    Cal (duration i ν a) (fun n => windows i ν n a) :=
  fun n => pw.finite_action i ν n a

theorem fourth (a : Data i) (t : ℝ) :
    Q i ν a t = charge i ((pw.nativeFlows i ν).velocity a t) ^ 2 :=
  (pw.nativeFlows i ν).critical_fourth a t

theorem read_windows (a : Data i) :
    (fun n => windows i ν n a) = series ν.val (duration i ν a) (Q i ν a) := by
  classical
  funext n
  unfold windows Evolution.action series cost
  refine congrArg (fun z : ℝ≥0∞ => ((ENNReal.ofReal ν.val) ^ 3)⁻¹ * z) ?_
  apply lintegral_congr
  intro t
  by_cases ht : (U i ν).active n a t
  · have hh : 0 ≤ t ∧ t < horizon n ∧ ENNReal.ofReal t < duration i ν a := ht
    rw [if_pos ht, density, if_pos hh] <;> rfl
  · have hh : ¬ (0 ≤ t ∧ t < horizon n ∧ ENNReal.ofReal t < duration i ν a) := ht
    rw [if_neg ht, density, if_neg hh]

theorem compact (a : Data i) (t : ℝ) (ht : 0 < t)
    (hl : ENNReal.ofReal t < duration i ν a) :
    cost ν.val (duration i ν a) (Q i ν a) t < ⊤ := by
  obtain ⟨B,hB,h⟩ := (pw.nativeFlows i ν).compact_charge a t ht.le hl
  refine cost_finite ν.property t (b := B ^ 2)
    (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hB.ne)) ?_
  intro r hr
  rw [fourth]
  exact ENNReal.pow_le_pow_left (h r ⟨hr.1, hr.2.le⟩)

/-- No analytic or probabilistic premise. -/
theorem finite_implies_global (a : Data i) (hj : J i ν a < ⊤) :
    duration i ν a = ⊤ :=
  global_of_finite (calibrated i ν a) hj

theorem total_null_implies_cell
    (h : selectedLaw i {a | J i ν a = ⊤} = 0) :
    ZeroDefect (selectedLaw i) (windows i ν) := by
  apply (zeroDefect_iff_horizon_null _ _).mpr
  intro n
  refine measure_mono_null ?_ h
  intro a ha
  change windows i ν n a = ⊤ at ha
  exact top_unique (ha.ge.trans (window_le (fun m => windows i ν m a) n))

/-- This needs only the indicated cell of CX. It is an equality, not a
claim that either side is zero. -/
theorem residual (cx : ZeroDefect (selectedLaw i) (windows i ν)) :
    selectedLaw i {a | J i ν a = ⊤} = selectedLaw i (escaping i ν) :=
  residual_mass (selectedLaw i) (duration i ν) (windows i ν) (calibrated i ν)
    ((zeroDefect_iff_horizon_null _ _).mp cx)

/-- In particular, even before a Fourier realization is supplied one
can isolate the exact outstanding deterministic branch. -/
theorem bad_split :
    {a | J i ν a = ⊤} = {a | duration i ν a ≠ ⊤} ∪ escaping i ν :=
  failure_union (duration i ν) (windows i ν) (calibrated i ν)

def Tight : Prop := ∀ a : Data i, duration i ν a = ⊤ → J i ν a < ⊤

theorem pathwise (p : Tight i ν) (a : Data i) :
    J i ν a < ⊤ ↔ duration i ν a = ⊤ :=
  total_iff (calibrated i ν a) (p a)

theorem no_escape (p : Tight i ν) : escaping i ν = ∅ :=
  Set.eq_empty_of_forall_notMem fun a ha => (p a ha.1).ne ha.2

theorem finite_eq_domain (p : Tight i ν) :
    finiteSet i ν = regularityDomain (windows i ν) := by
  ext a
  exact (pathwise i ν p a).trans (global_iff_all (calibrated i ν a))

theorem finite_eq_trace (p : Tight i ν) :
    finiteSet i ν = (pw.selected i ν).admitted :=
  (finite_eq_domain i ν p).trans ((pw.action_eq i ν).trans (pw.trace_eq i ν).symm)

theorem finite_measurable (p : Tight i ν) : MeasurableSet (finiteSet i ν) := by
  rw [finite_eq_trace i ν p]
  exact (pw.nativeGraphs i ν).measurable_admitted

theorem cell_iff_full (p : Tight i ν) :
    ZeroDefect (selectedLaw i) (windows i ν) ↔ selectedLaw i (finiteSet i ν) = 1 := by
  change selectedLaw i (regularityDomain (windows i ν))ᶜ = 0 ↔ _
  rw [← finite_eq_domain i ν p]
  exact NativeImports.Nativizer02.ProbabilityMass.prob_compl_eq_zero_iff
    (μ := selectedLaw i) (finite_measurable i ν p)

theorem cell_iff_null (p : Tight i ν) :
    ZeroDefect (selectedLaw i) (windows i ν) ↔
      selectedLaw i {a | J i ν a = ⊤} = 0 :=
  (zeroDefect_iff_horizon_null _ _).trans
    (null_iff_windows (selectedLaw i) (duration i ν) (windows i ν)
      (calibrated i ν) p).symm

/-- The two alternatives instantiate different deterministic lemmas.
Only the spectral option is needed for the short d≥5 proof. -/
def ShellInput : Prop :=
  ∀ a : Data i, duration i ν a = ⊤ →
    ∃ (N : ℕ) (E K : ℝ), Nonempty (Spectral i.1.val N E K (Q i ν a))

def chargeAt (a : Data i) (t : ℝ) : ℝ :=
  (charge i ((pw.nativeFlows i ν).velocity a t)).toReal

theorem q_read (a : Data i) (ha : duration i ν a = ⊤)
    (t : ℝ) (ht : 0 ≤ t) : Q i ν a t = ENNReal.ofReal (chargeAt i ν a t ^ 2) := by
  have hl : ENNReal.ofReal (t + 1) < duration i ν a := by
    rw [ha]
    exact ENNReal.ofReal_lt_top
  obtain ⟨B,hB,h⟩ := (pw.nativeFlows i ν).compact_charge a (t + 1) (by linarith) hl
  have hf : charge i ((pw.nativeFlows i ν).velocity a t) ≠ ⊤ :=
    ne_top_of_le_ne_top hB.ne (h t ⟨ht, by linarith⟩)
  unfold chargeAt
  rw [fourth, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]

/-- Shortest native input for BX29. Charge is read directly from the
PW velocity. The remaining records contain only finite-strip information. -/
def BandInput : Prop :=
  ∀ a : Data i, duration i ν a = ⊤ →
    ∃ (N : ℕ) (E K : ℝ), 1 ≤ N ∧ 0 ≤ E ∧ 0 ≤ K ∧
      ContinuousOn (chargeAt i ν a) (Set.Ici (horizon N)) ∧
      ∀ t, horizon N ≤ t → ∃ k : ℝ, k ^ 2 * t ≤ K ∧
        Nonempty (Dyadic.Bands i.1.val E k (chargeAt i ν a t))

theorem shells_of_bands (p : BandInput i ν) : ShellInput i ν := by
  intro a ha
  obtain ⟨N,E,K,hn,he,hk,hc,hs⟩ := p a ha
  refine ⟨N,E,K,spectral_of_bands hn he hk (chargeAt i ν a) hc ?_ hs⟩
  intro t ht
  exact q_read i ν a ha t (le_trans (show 0 ≤ horizon N by unfold horizon; positivity) ht)

theorem tight_of_shells (hd : 3 ≤ i.1.val) (s : ShellInput i ν) : Tight i ν := by
  intro a ha
  obtain ⟨N,E,K,⟨h⟩⟩ := s a ha
  have hf : windows i ν N a ≠ ⊤ := (global_iff_all (calibrated i ν a)).mp ha N
  unfold J
  rw [read_windows]
  apply spectral_total h hd ν.property
  have hw := congrFun (read_windows i ν a) N
  exact lt_top_iff_ne_top.mpr (fun he => hf (hw.trans he))

def order : ℝ := ((i.1.val : ℝ) - 2) / 2
def factor : ℝ := (2 : ℝ) ^ i.1.val

theorem order_gt (hd : 5 ≤ i.1.val) : 1 < order i := by
  have hh : (5 : ℝ) ≤ i.1.val := by exact_mod_cast hd
  unfold order
  linarith

theorem factor_pos : 0 < factor i := by unfold factor; positivity

/-- E is a squared initial energy. Instantiating this interface with the
physical energy requires its analytic construction. The compact action
field of Weighted.Path is obtained from the native flow above. -/
structure EnergyInput (a : Data i) (E : ℝ) where
  energy : 0 ≤ E
  C : ℝ → ℝ
  nonneg : ∀ t, 0 < t → ENNReal.ofReal t < duration i ν a → 0 ≤ C t
  weighted : ∀ t, 0 < t → ENNReal.ofReal t < duration i ν a →
    Weighted.Window ν.val (factor i) t (C t) (Weighted.majorant ν.val (order i) E t)
  segment : ∀ t u, 0 < t → t < u → ENNReal.ofReal u < duration i ν a →
    Weighted.Segment ν.val (factor i) (u - t) (C t)
      (cost ν.val (duration i ν a) (Q i ν a) t)
      (cost ν.val (duration i ν a) (Q i ν a) u)

def assemble (a : Data i) (E : ℝ) (s : EnergyInput i ν a E) :
    Weighted.Path ν.val (factor i) (order i) E (duration i ν a) (Q i ν a) :=
  ⟨s.energy, s.C, s.nonneg, compact i ν a, s.weighted, s.segment⟩

def H (E : ℝ) := Weighted.cutoff ν.val (factor i) (order i) E

theorem one_index (hd : 5 ≤ i.1.val) (a : Data i) (E : ℝ)
    (s : EnergyInput i ν a E) :
    (windows i ν ⌊H i ν E⌋₊ a ≠ ⊤ ↔ J i ν a < ⊤) ∧
    (J i ν a = ⊤ ↔ duration i ν a ≤ ENNReal.ofReal (H i ν E)) := by
  have h := calibrated i ν a
  rw [read_windows] at h
  have hi := (assemble i ν a E s).one_index ν.property (factor_pos i) (order_gt i hd) h
  rw [← read_windows i ν a] at hi
  exact hi

theorem tight_of_energy (hd : 5 ≤ i.1.val)
    (s : ∀ a : Data i, ∃ E, Nonempty (EnergyInput i ν a E)) :
    Tight i ν := by
  intro a ha
  obtain ⟨E, ⟨p⟩⟩ := s a
  apply (one_index i ν hd a E p).1.mp
  exact (global_iff_all (calibrated i ν a)).mp ha _

theorem tail (hd : 5 ≤ i.1.val) (a : Data i) (E T : ℝ) (s : EnergyInput i ν a E)
    (ht : 0 < T) (hl : ENNReal.ofReal T < duration i ν a) (he : H i ν E ≤ T) :
    J i ν a ≤ cost ν.val (duration i ν a) (Q i ν a) T +
      ENNReal.ofReal (Weighted.majorant ν.val (order i) E T ^ 2 / (2 * ν.val ^ 4)) := by
  unfold J
  rw [read_windows]
  exact (assemble i ν a E s).remaining ν.property (factor_pos i) (order_gt i hd) ht hl he

/-- Application of (54) to the native J. The analytic input is per path.
Gaussianity enters here through the explicit energy tail estimate of BX07. -/
theorem late {I : Type*} (v : I → MMSM.RealViscosity)
    (hd : 5 ≤ i.1.val) (E : Data i → ℝ)
    (s : ∀ j a, Nonempty (EnergyInput i (v j) a (E a)))
    (he : ∀ a, 0 ≤ E a) {T l δ m : ℝ}
    (ht : 0 < T) (hl : 0 < l) (hv : ∀ j, l ≤ (v j).val) (hδ : 0 ≤ δ)
    (hg : ∀ r : ℝ, 0 ≤ r → selectedLaw i {a | r < E a} ≤
      ENNReal.ofReal (Real.exp (1 / 2 - r / (4 * m)))) :
    let B := Consequences.energyScale (order i) (Weighted.g (order i)) T l *
      min ((1 / (2 * factor i)) ^ 2) (Real.sqrt (2 * δ))
    (⨆ j, selectedLaw i {a | ENNReal.ofReal T < duration i (v j) a ∧
      cost (v j).val (duration i (v j) a) (Q i (v j) a) T + ENNReal.ofReal δ <
      J i (v j) a}) ≤ min 1 (ENNReal.ofReal (Real.exp (1 / 2 - B / (4 * m)))) := by
  have hc := order_gt i hd
  have hpos : 0 < Weighted.g (order i) :=
    Real.rpow_pos_of_pos (sub_pos.mpr hc) _
  refine Consequences.lateProbability (selectedLaw i) E (fun j => (v j).val)
    (fun j => duration i (v j))
    (fun j a => cost (v j).val (duration i (v j) a) (Q i (v j) a) T)
    (fun j => J i (v j)) (κ := (1 / (2 * factor i)) ^ 2) (δ := δ)
    (m := m) (zero_le_one.trans hc.le) hpos ht hl hv (sq_nonneg _) hδ he hg ?_
  intro j a hact hb
  obtain ⟨w⟩ := s j a
  unfold J
  rw [read_windows]
  exact (assemble i (v j) a (E a) w).normalized (v j).property
    (factor_pos i) hc ht hact hb

end MMSMPhysical.TotalAction.Native
end
