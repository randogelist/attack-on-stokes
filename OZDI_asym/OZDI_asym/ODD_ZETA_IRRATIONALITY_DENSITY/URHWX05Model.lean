import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Completion
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Window

/-!
# WX-05. Matching the two readings on one object

U is the pole-cleared Euler continuation. J is the corrected completion.
Each is identified up to its own strip unit. Neither the finite statistic
nor the full logarithmic derivative takes a zero sum as input.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter TheEndOfRH LanglandsAssembly
open scoped Topology

structure EulerMatch (H : StripLFamily) (m : H.Object) where
  data : PrimeData
  U : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ U {s | 0 < s.re}
  identify : StripMatch H m U
  euler : ∀ s : ℂ, 1 < s.re → ∃ z : ℂ,
    HasSum (fun q => data.logTerm q s) z ∧ U s = data.pole.eval s * Complex.exp z

/-- Sufficient local inputs. DiskLimit and CompactRecovery are the
remaining analytic work even after the arithmetic matches are supplied. -/
structure Model (H : StripLFamily) (m : H.Object) where
  completed : Completion H m
  arithmetic : EulerMatch H m
  disks : completed.DiskLimit
  recovery : CompactRecovery H m arithmetic.data.statistic

variable {H : StripLFamily} {m : H.Object}

def Model.ofComparison (C : Completion H m) (A : EulerMatch H m) (hd : C.DiskLimit)
    (hk : KernelLimit) (hl : LocalComparison H m A.data) : Model H m :=
  ⟨C, A, hd, (recovery_iff H m hk A.data).mpr hl⟩

theorem Model.same_zeros (M : Model H m) {s : ℂ} (hs : InCriticalStrip s) :
    M.completed.J s = 0 ↔ M.arithmetic.U s = 0 :=
  (M.completed.identify.zero_iff hs).trans (M.arithmetic.identify.zero_iff hs).symm

theorem Model.same_orders (M : Model H m) (s : Mark H m) :
    analyticOrderNatAt M.completed.J s.val = analyticOrderNatAt M.arithmetic.U s.val :=
  (M.completed.identify.order s).trans (M.arithmetic.identify.order s).symm

def Model.axis (M : Model H m) :
    AxisReadout (H.marked.nontrivialZero m) oddAnchor M.completed.full
      (reading M.arithmetic.data.statistic) :=
  readout H m M.completed.reflection (M.completed.exhausts M.disks) M.recovery

/-- The order-sensitive completion route has the same readings and measure. -/
def Model.viaCentered (M : Model H m) :
    AxisReadout (H.marked.nontrivialZero m) oddAnchor M.completed.full
      (reading M.arithmetic.data.statistic) :=
  strip_odd_readout (H := H) m M.completed.centered (M.axis.integrable 0) M.axis.gap

/-- The strip-unit sector uses the Euler product 1, with no poles. -/
def unitData : PrimeData := ⟨fun _ => 0, 1⟩

theorem unit_approx (X : ℕ) : unitData.approx X = fun _ => 1 := by
  have hg : unitData.germ X = fun _ => 1 := by
    funext w
    simp [PrimeData.germ, PrimeData.logTerm, unitData]
  funext s
  rw [PrimeData.approx, hg, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [iteratedDeriv_const, hk]
  · simp

theorem unit_statistic (X : ℕ) (φ : TestFunction) : unitData.statistic X φ = 0 := by
  simp [PrimeData.statistic, PrimeData.jump, PrimeData.slope, unit_approx]

section Empty

variable (h : ¬ Nonempty (Mark H m))

include h in
theorem no_zero (s : ℂ) (hs : s ∈ strip) : H.value m s ≠ 0 :=
  fun hz => h ⟨⟨s, hs, hz⟩⟩

def unitMatch : StripMatch H m (fun _ => 1) where
  analytic := analyticOnNhd_const
  factor := fun s => (H.value m s)⁻¹
  regular := fun s hs => (strip_analytic H m s hs).inv (no_zero h s hs)
  nonzero := fun s hs => inv_ne_zero (no_zero h s hs)
  samples := by
    obtain ⟨p, hp, _⟩ := H.nonzero m
    refine ⟨p, hp, Eventually.frequently ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (strip_open.mem_nhds hp)] with s hs
    exact (inv_mul_cancel₀ (no_zero h s hs)).symm

def unitCompletion : Completion H m where
  J := fun _ => 1
  entire := analyticOnNhd_const
  identify := unitMatch h
  inside := fun _ hz => (one_ne_zero hz).elim
  ω := 1
  nonzero := one_ne_zero
  equation := by
    intro s _
    simp

def unitEuler : EulerMatch H m where
  data := unitData
  U := fun _ => 1
  analytic := analyticOnNhd_const
  identify := unitMatch h
  euler := by
    intro s _
    refine ⟨0, ?_, by simp [unitData]⟩
    simp [PrimeData.logTerm, unitData]

/-- No disk formula or Poisson-kernel hypothesis is needed here. -/
def unitModel : Model H m where
  completed := unitCompletion h
  arithmetic := unitEuler h
  disks := by
    intro j
    refine ⟨fun n => (n : ℝ), tendsto_natCast_atTop_atTop, ?_⟩
    have hempty (R : ℝ) : (unitCompletion h).disk R = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun s _ => h ⟨s⟩
    have hf : (unitCompletion h).full j = 0 := by
      simp [Completion.full, unitCompletion]
    simp only [hempty, Finset.sum_empty, hf]
    exact tendsto_const_nhds
  recovery := by
    intro j N
    let _ : IsEmpty (Mark H m) := ⟨fun s => h ⟨s⟩⟩
    change Tendsto (fun X => unitData.statistic X (oddTest j N)) atTop _
    simp only [unit_statistic, tsum_empty]
    exact tendsto_const_nhds

end Empty

/-- The one-left-zero family cannot supply even the weaker readout. -/
theorem no_left_model : ¬ Nonempty (Model Scope.leftFamily ()) := by
  rintro ⟨M⟩
  exact Scope.left_no_readout _ _ _ ⟨M.axis⟩

end Secondgen.Admission.OddURH.WX05

end
