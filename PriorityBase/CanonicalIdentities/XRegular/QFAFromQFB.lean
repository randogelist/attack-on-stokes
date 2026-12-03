import XRegular.QFAMod

/-! Euclidean mild windows from the datum-only periodic QFB theorem. -/
namespace AttackOnStokes.QFAEquivalence3

open Filter MeasureTheory Set SingularClosure MethbokeAddon.QuasiFeffermanA
open scoped Topology

/-- At every strict QFB tail start, keep the energy equality and unique future
of the original periodic path. Each later slice starts a positive whole-space
mild window whose velocity approaches that periodic path's smooth
representative in L² on the prescribed ball. -/
def QFAFromQFBPath {ν : ℝ} (hν : 0 < ν) (b : CriticalPhysicalL2)
    (u : SingularClosure.Velocity) (G : QuasiFeffermanB.WeakGradientTrajectory) : Prop :=
  ∀ τ : ℝ, QuasiFeffermanB.cutoff b ν < τ →
    QuasiFeffermanB.TailEnergyEquality ν u G τ ∧ QuasiFeffermanB.UniqueFuture ν u G τ ∧
    ∃ V P, QuasiFeffermanB.ClassicalTail ν τ V P ∧
      (∀ s ≥ τ, u s =ᵐ[volume.restrict unitCube] V s) ∧
      ∀ s ≥ τ, ∀ R > (0 : ℝ), ∃ w : LocalizedMildWindow ν hν (V s) R,
        Tendsto (fun z : Icc (0 : ℝ) w.duration =>
          ∫ x in Metric.closedBall (0 : Space) R, ‖(w.path.val.1 z).val 0 x - V (s + z.val) x‖ ^ 2)
          (𝓝 (⟨0, le_rfl, w.duration_pos.le⟩ : Icc (0 : ℝ) w.duration)) (𝓝 0)

/-- Every admissible torus datum has one weak path valid simultaneously for
all requested tail times. The same Euclidean conclusion holds for every
other admissible path from the datum. -/
theorem qfa_from_qfb_datum {ν : ℝ} (hν : 0 < ν) (b : CriticalPhysicalL2)
    (hb : QuasiFeffermanB.EnergySigmaZero b) :
    (∃ u G, CriticalLerayHopf ν b u G ∧ QFAFromQFBPath hν b u G) ∧
    ∀ u G, CriticalLerayHopf ν b u G → QFAFromQFBPath hν b u G := by
  obtain ⟨⟨u, G, hu⟩, tails⟩ := QuasiFeffermanB.QUASI_FEFFERMAN_B_COMPOSED ν hν b hb
  have every : ∀ v H, CriticalLerayHopf ν b v H → QFAFromQFBPath hν b v H := by
    intro v H hv τ hτ
    obtain ⟨_, he, hf⟩ := (tails v H hv).2 τ hτ
    obtain ⟨V, P, hc, hrep, windows⟩ := qfb_to_wholeSpace_mild hν hb hv hτ
    refine ⟨he, hf, V, P, hc, hrep, ?_⟩
    intro s hs R hR
    obtain ⟨w⟩ := windows s hs R hR
    exact ⟨w, w.local_error_tendsto hc hs⟩
  exact ⟨⟨u, G, hu, every u G hu⟩, every⟩

end AttackOnStokes.QFAEquivalence3
