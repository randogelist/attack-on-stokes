import StrongMeasuremanPhysicalSelection
import StrongMeasuremanPhysicalCoordinate
import StrongMeasuremanSelectedTrace
import StrongMeasuremanWindows

/-! # The compatible-family model of physically realized exact reference charts

Its finite representatives are strict M7 charts centered at an ordinary
solution on the closed slab, with zero correction and the original readout.
Taking the equal-trace quotient removes the choice of chart or extension.
The global witness retains a compatible family and its ordinary velocity and
normalized pressure on the half-line. -/

namespace StrongMeasureman.PhysicalFamily

open AttackOnStokes AttackOnStokes.Bridges SingularClosure Set
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open scoped ContDiff

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

abbrev horizon (n : ℕ) : ℝ := (n : ℝ) + 1

theorem horizon_pos (n : ℕ) : 0 < horizon n := by unfold horizon; positivity

/-- An order-one-half datum is smooth when it encodes a real smooth,
solenoidal, mean-zero, periodic initial field. -/
def smoothDatum (z : StokesSpectrum.H PhysicalChart.M) : Prop :=
  ∃ a : SmoothDatum, PhysicalData.initial a.val a.property = z

/-- All physical Fourier modes of the native Stokes velocity equal those of
the supplied real field, at every time of the closed slab. -/
def decodes {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : Periodic.Window T) (u : Velocity) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ (k : FourierTrace.Lattice 3) (i : Fin 3),
    FourierTrace.coefficients PhysicalChart.M (1 / 2)
      (StokesEvaluation.trace (FourierTrace.scale PhysicalChart.M) hT
        (GraphData.solve PhysicalChart.M false hT hν x) t) k i = datumFourierCoeff (u t) k.val i

/-- The actual Stokes trajectory has a jointly smooth representative on the
closed slab; each of its slices is smooth, periodic, solenoidal and mean-zero. -/
def smoothRef {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (x : Periodic.Window T) : Prop :=
  ∃ u : Velocity, ContDiffOn ℝ ∞ (fun z : ℝ × Vec => u z.1 z.2)
      {z : ℝ × Vec | z.1 ∈ Icc 0 T} ∧
    (∀ t ∈ Icc 0 T, SmoothSigmaZero (u t)) ∧ decodes hT hν x u

abbrev Representative {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) :=
  GGHRegularRepresentative (Periodic.product hT hν) (Periodic.heat hν) Periodic.trace
    smoothDatum (smoothRef hT hν)

theorem smoothRef_prefix {T S ν : ℝ} (hT : 0 < T) (hν : 0 < ν) {a : Field}
    {u : Velocity} {p : Pressure} (F : InitialClassicalFront ν S a u p) (hTS : T < S) :
    smoothRef hT hν (PhysicalData.prefixData hν F hT hTS) := by
  refine ⟨u, F.velocity_smooth.mono (fun _ hz => ⟨hz.1, hz.2.trans_lt hTS⟩),
    fun t ht => initial_front_smooth_slices ν S a u p F t ⟨ht.1, ht.2.trans_lt hTS⟩, ?_⟩
  exact PhysicalGraph.prefix_trace hT hν F hTS _

/-- The finite selected model keeps strict exact-reference M7 witnesses together
with their physical realization through the endpoint of the slab. -/
structure Witness {ν : ℝ} (hν : 0 < ν) (n : ℕ) where
  datum : SmoothDatum
  endTime : ℝ
  extendsWindow : horizon n < endTime
  velocity : Velocity
  pressure : Pressure
  front : InitialClassicalFront ν endTime datum.val velocity pressure
  representative : Representative (horizon_pos n) hν
  center_eq : representative.chart.reference =
    PhysicalData.prefixData hν front (horizon_pos n) extendsWindow
  correction_zero : representative.correction = 0
  original_readout : representative.readout = PhysicalData.initial datum.val datum.property

/-- Any ordinary front supplies a real strict chart with no smallness premise. -/
def ofFront {ν S : ℝ} (hν : 0 < ν) (n : ℕ) (a : SmoothDatum)
    {u : Velocity} {p : Pressure} (F : InitialClassicalFront ν S a.val u p)
    (hS : horizon n < S) : Witness hν n := by
  let hT := horizon_pos n
  let x := PhysicalData.prefixData hν F hT hS
  have hw := Periodic.representative_of_smooth_hit hT hν smoothDatum (smoothRef hT hν)
    (PhysicalData.initial a.val a.property) x (smoothRef_prefix hT hν F hS) ⟨a, rfl⟩
    (PhysicalHit.prefix_hit hT hν F hS a.property)
  exact ⟨a, S, hS, u, p, F, hw.choose, hw.choose_spec.1, hw.choose_spec.2.1, hw.choose_spec.2.2⟩

/-- Restriction reconstructs the shorter exact chart from the same ordinary front. -/
def windows {ν : ℝ} (hν : 0 < ν) : Windows SmoothDatum where
  Witness := Witness hν
  trace := fun _ w => w.datum
  shorten := by
    intro m n hmn a ha
    obtain ⟨w, rfl⟩ := ha
    have h : horizon m ≤ horizon n := by unfold horizon; exact_mod_cast Nat.add_le_add_right hmn 1
    exact ⟨ofFront hν m w.datum w.front (h.trans_lt w.extendsWindow), rfl⟩

abbrev Family {ν : ℝ} (hν : 0 < ν) := (windows hν).Family

def familyDatum {ν : ℝ} {hν : 0 < ν} (f : Family hν) : SmoothDatum :=
  (windows hν).read 0 (f.atWindow 0)

/-- Every finite class carries an ordinary front of its own original datum. -/
theorem family_regular {ν : ℝ} {hν : 0 < ν} (f : Family hν) :
    XRegular.Regular3 ν (familyDatum f).val := by
  apply SelectedTrace.regular_of_fronts ν hν (familyDatum f)
  intro n
  obtain ⟨w, hw⟩ := (windows hν).read_mem n (f.atWindow n)
  have he : w.datum = familyDatum f := hw.trans ((windows hν).family_trace_constant f n)
  rw [← he]
  exact ⟨w.velocity, w.pressure, initial_front_restrict ν w.endTime (horizon n) w.datum.val
    w.velocity w.pressure w.front w.extendsWindow.le⟩

/-- A global representative of this model includes the compatible family and
the ordinary half-line solution at its original datum. -/
structure Global {ν : ℝ} (hν : 0 < ν) where
  family : Family hν
  velocity : Velocity
  pressure : Pressure
  solution : GlobalSmoothNSE ν (familyDatum family).val velocity pressure

def trace {ν : ℝ} {hν : 0 < ν} (g : Global hν) : SmoothDatum := familyDatum g.family

/-- Every compatible family is realized by a global representative. -/
def realization {ν : ℝ} (hν : 0 < ν) : (windows hν).Realization (trace (hν := hν)) where
  atWindow g := g.family.atWindow
  trace_preserved g := (windows hν).family_trace_constant g.family
  realize f := by
    obtain ⟨u, p, H⟩ := family_regular f
    exact ⟨⟨f, u, p, H⟩, fun _ => rfl⟩

/-- The glued velocity and normalized pressure agree with every representative
of the appropriate class at every time, including the closed right endpoint. -/
theorem agrees {ν : ℝ} {hν : 0 < ν} (g : Global hν) {n : ℕ} (w : Witness hν n)
    (hc : Quotient.mk _ w = g.family.atWindow n) {t : ℝ} (ht : t ∈ Icc 0 (horizon n)) :
    w.velocity t = g.velocity t ∧ w.pressure t = g.pressure t := by
  have hd : w.datum = trace g :=
    (congrArg ((windows hν).read n) hc).trans ((windows hν).family_trace_constant g.family n)
  have G := global_front g.solution w.endTime
  have hf : InitialClassicalFront ν w.endTime w.datum.val g.velocity g.pressure := by
    rw [hd]; exact G
  have hS := (horizon_pos n).trans w.extendsWindow
  apply initial_classical_front_unique ν w.endTime w.endTime _ _ _ _ _ hν hS hS w.front hf
  exact ⟨ht.1, lt_min (ht.2.trans_lt w.extendsWindow) (ht.2.trans_lt w.extendsWindow)⟩

/-- The selected native center literally decodes to the glued ordinary
velocity at every time of its closed window. -/
theorem center_decodes {ν : ℝ} {hν : 0 < ν} (g : Global hν) {n : ℕ} (w : Witness hν n)
    (hc : Quotient.mk _ w = g.family.atWindow n) :
    decodes (horizon_pos n) hν w.representative.chart.reference g.velocity := by
  rw [w.center_eq]
  intro t ht k i
  exact (PhysicalGraph.prefix_trace (horizon_pos n) hν w.front w.extendsWindow _ t ht k i).trans
    (congrArg (fun v => datumFourierCoeff v k.val i) (agrees g w hc ht).1)

/-- The single native half-line coordinate agrees with the actual reference
of every representative of the window class, in both trace and L² force. -/
theorem coordinate_matches_center {ν : ℝ} {hν : 0 < ν} (g : Global hν) {n : ℕ} (w : Witness hν n)
    (hc : Quotient.mk _ w = g.family.atWindow n) :
    TorusHorizonResponse.MatchesWindow (PhysicalCoordinate.ofOrbit hν g.solution) n
      w.representative.chart.reference := by
  let T := horizon n
  have hT := horizon_pos n
  have hd : w.datum = trace g :=
    (congrArg ((windows hν).read n) hc).trans ((windows hν).family_trace_constant g.family n)
  have he : PhysicalData.initial w.datum.val w.datum.property =
      PhysicalData.initial (trace g).val (trace g).property :=
    congrArg (fun a : SmoothDatum => PhysicalData.initial a.val a.property) hd
  have same := PhysicalSelection.prefixData_restrict hν hT (le_refl T) w.extendsWindow
    (lt_add_one T) w.front (global_front g.solution (T + 1)) he
  have raw : PhysicalData.prefixData hν (global_front g.solution (T + 1)) hT (lt_add_one T) =
      PhysicalData.orbitData hν g.solution T := PhysicalData.prefixData_eq_orbitData hν g.solution hT
  dsimp only at same
  rw [raw] at same
  rw [w.center_eq]
  have orbit := PhysicalCoordinate.matchesWindow hν g.solution n
  exact ⟨same.1.trans orbit.1, orbit.2.trans same.2.symm⟩

/-- Every given ordinary orbit supplies a family with its own velocity, pressure
and initial trace, with actual strict chart witnesses at every horizon. -/
theorem exists_of_orbit {ν : ℝ} (hν : 0 < ν) (a : SmoothDatum)
    {u : Velocity} {p : Pressure} (H : GlobalSmoothNSE ν a.val u p) :
    ∃ g : Global hν, trace g = a ∧ g.velocity = u ∧ g.pressure = p := by
  have ha : a ∈ ⋂ n, (windows hν).admitted n := by
    apply mem_iInter.mpr
    intro n
    exact ⟨ofFront hν n a (global_front H (horizon n + 1)) (lt_add_one _), rfl⟩
  obtain ⟨f, hf⟩ := (windows hν).exists_family_of_mem_iInter a ha
  have he : familyDatum f = a := hf 0
  have hg : GlobalSmoothNSE ν (familyDatum f).val u p := by rw [he]; exact H
  exact ⟨⟨f, u, p, hg⟩, he, rfl, rfl⟩

theorem range_trace_eq_regular {ν : ℝ} (hν : 0 < ν) :
    range (trace (hν := hν)) = {a : SmoothDatum | XRegular.Regular3 ν a.val} := by
  ext a
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.velocity, g.pressure, g.solution⟩
  · rintro ⟨u, p, H⟩
    obtain ⟨g, hg, _⟩ := exists_of_orbit hν a H
    exact ⟨g, hg⟩

theorem range_trace_eq_iInter {ν : ℝ} (hν : 0 < ν) :
    range (trace (hν := hν)) = ⋂ n, (windows hν).admitted n :=
  (windows hν).range_global_eq_iInter (realization hν)

end
end StrongMeasureman.PhysicalFamily
