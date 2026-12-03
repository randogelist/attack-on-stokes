import ModifiedNSE.AllDimensions
import Spine.M09.RegularRetraction

/-! The finite-horizon M7 readout criterion for the native D1-TRANSFER data.
The whole-space datum in this packet is solenoidal Schwartz. A native GGH
retraction is supplied separately on each domain and horizon. Its codomain
requires an actual unforced solution with the specified initial trace. -/

namespace AttackOnStokes.Bridges.D1_TRANSFER

open ModifiedNSE ModifiedNSE.AllDimensions
open scoped ENNReal

/-- Finite horizons 1, 2, ... suffice to detect a finite maximal lifetime. -/
private abbrev horizon (n : ℕ) : ℝ := (n : ℝ) + 1

def WholeSlab {d : ℕ} (ν : ℝ) (n : ℕ) (a : Euclidean.Datum d) : Prop :=
  ∃ u p, Euclidean.Evolution ν a u p (ENNReal.ofReal (horizon n))

def TorusSlab {d : ℕ} (ν : ℝ) (n : ℕ) (a : PeriodicDatum d) : Prop :=
  ∃ u p, Periodic.ClassicalOn ν a.val u p (horizon n)

/-- M7 on the chosen data core: the actual specified readout fixes each datum,
on every positive integer horizon. No universal coverage witness is selected here. -/
def M7ExactReadout {D : Type*} {slab : ℕ → D → Prop}
    (P : (n : ℕ) → GGHRegularRetraction D (slab n)) : Prop :=
  ∀ n a, ((P n).project a).val = a

private theorem top_of_cofinal_slabs {τ : ℝ≥0∞}
    (bound : ∀ n : ℕ, ENNReal.ofReal (horizon n) ≤ τ) : τ = ⊤ := by
  by_contra hfinite
  obtain ⟨n, hn⟩ := exists_nat_gt τ.toReal
  have hlt : τ < ENNReal.ofReal (horizon n) := by
    calc
      τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal hfinite).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr
        (by unfold horizon; linarith)
  exact (not_lt_of_ge (bound n)) hlt

private theorem wholeSlab_of_regular {d : ℕ} {ν : ℝ} {a : Euclidean.Datum d}
    (reg : Euclidean.Regular ν a) (n : ℕ) : WholeSlab ν n a := by
  obtain ⟨u, p, sol⟩ := reg
  have active {t : ℝ} (h : Euclidean.Active (ENNReal.ofReal (horizon n)) t) :
      Euclidean.Active ⊤ t := ⟨h.1, ENNReal.ofReal_lt_top⟩
  obtain ⟨B, cap⟩ := sol.energy_bound
  exact ⟨u, p, {
    positive := ENNReal.ofReal_pos.mpr (by unfold horizon; positivity)
    velocity_smooth := sol.velocity_smooth.mono (fun _ hz => active hz)
    pressure_smooth := sol.pressure_smooth.mono (fun _ hz => active hz)
    initial := sol.initial
    solenoidal := fun t ht => sol.solenoidal t (active ht)
    equation := fun t ht => sol.equation t (active ht)
    finite_slices := fun t ht => sol.finite_slices t (active ht)
    sobolev_windows := fun m H hH _ => sol.sobolev_windows m H hH ENNReal.ofReal_lt_top
    energy_bound := ⟨B, fun t ht => cap t (active ht)⟩ }⟩

/-- Local native existence of maximal fronts is a separate input on each domain. -/
structure NativeFronts (d : ℕ) (ν : ℝ) : Prop where
  whole : ∀ a : Euclidean.Datum d, ∃ u p τ, Euclidean.MaximalFront ν a u p τ
  torus : ∀ a : PeriodicDatum d, ∃ u p τ, Periodic.MaximalFront ν a.val u p τ

variable {d : ℕ} {ν : ℝ}

/-- The two regularity questions reduce separately to exact finite-horizon GGH
readout. Slab witnesses can differ with the horizon; maximality bounds them all. -/
theorem nse_iff_m7_readouts (fronts : NativeFronts d ν)
    (R : (n : ℕ) → GGHRegularRetraction (Euclidean.Datum d) (WholeSlab ν n))
    (T : (n : ℕ) → GGHRegularRetraction (PeriodicDatum d) (TorusSlab ν n)) :
    (NSE_A d ν ↔ M7ExactReadout R) ∧ (NSE_B d ν ↔ M7ExactReadout T) := by
  constructor
  · constructor
    · intro h n
      exact (GGH_RETRACTION_ID_IFF_CLOSURE (R n)).mpr (fun a => wholeSlab_of_regular (h a) n)
    · intro h a
      obtain ⟨u, p, τ, f⟩ := fronts.whole a
      apply (Euclidean.regular_iff_top f).mpr
      apply top_of_cofinal_slabs
      intro n
      obtain ⟨v, q, sol⟩ := (GGH_RETRACTION_ID_IFF_CLOSURE (R n)).mp (h n) a
      exact f.maximal _ v q sol
  · constructor
    · intro h n
      apply (GGH_RETRACTION_ID_IFF_CLOSURE (T n)).mpr
      intro a
      obtain ⟨u, p, sol⟩ := h a
      exact ⟨u, p, sol _ (by unfold horizon; positivity)⟩
    · intro h a
      obtain ⟨u, p, τ, f⟩ := fronts.torus a
      apply (Periodic.regular_iff_lifetime_top f).mpr
      apply top_of_cofinal_slabs
      intro n
      obtain ⟨v, q, sol⟩ := (GGH_RETRACTION_ID_IFF_CLOSURE (T n)).mp (h n) a
      exact f.maximal _ v q (by unfold horizon; positivity) sol

/-- In every finite dimension the domain comparison is exactly transfer of M7
coverage on the two native data classes. -/
theorem nse_equivalence_iff_m7_transfer (fronts : NativeFronts d ν)
    (R : (n : ℕ) → GGHRegularRetraction (Euclidean.Datum d) (WholeSlab ν n))
    (T : (n : ℕ) → GGHRegularRetraction (PeriodicDatum d) (TorusSlab ν n)) :
    (NSE_A d ν ↔ NSE_B d ν) ↔ (M7ExactReadout R ↔ M7ExactReadout T) := by
  obtain ⟨hR, hT⟩ := nse_iff_m7_readouts fronts R T
  exact ⟨fun h => hR.symm.trans (h.trans hT), fun h => hR.trans (h.trans hT.symm)⟩

/-- The constructive conjecture on both domains suffices for both native
global regularity assertions. Its two exact-readout hypotheses remain open. -/
theorem nse_closure_of_m7 (fronts : NativeFronts d ν)
    (R : (n : ℕ) → GGHRegularRetraction (Euclidean.Datum d) (WholeSlab ν n))
    (T : (n : ℕ) → GGHRegularRetraction (PeriodicDatum d) (TorusSlab ν n))
    (wholeCoverage : M7ExactReadout R) (torusCoverage : M7ExactReadout T) :
    NSE_A d ν ∧ NSE_B d ν := by
  obtain ⟨hR, hT⟩ := nse_iff_m7_readouts fronts R T
  exact ⟨hR.mpr wholeCoverage, hT.mpr torusCoverage⟩

end AttackOnStokes.Bridges.D1_TRANSFER
