import Ramanujanse.T3Liouville.Restart.Spine.Cost
import Ramanujanse.T3Liouville.Restart.Spine.Split
import Ramanujanse.T3Liouville.Restart.Spine.Smooth
import SingularClosure.SobolevLimitBounds
import SingularClosure.SobolevFourierConstraints
import SingularClosure.SobolevSmoothRealization

/-! R08. Close the set of positive-time states in the strong Fourier H¹
topology. Its H² bound yields compactness. Its higher bounds ensure that
every point of the closure is represented by a smooth physical datum. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction MethbokeAddon.WeakFouriermanB
open AttackOnStokes.XRegular
open scoped Topology Interval

namespace T3Liouville.R89

abbrev H1 := TorusSobolev 1

/-- Only the behavior on the compact set matters. The projected datum can
be chosen independent of n since every state in this set is smooth. -/
def Realized {ν R : ℝ} {hν : 0 < ν} (P : CompactRestart ν hν R H1) : Prop :=
  ∀ z ∈ P.K, ∀ n : ℕ, datumFourierCoeff (P.project n z).val = z.val

private theorem close_states {ι : Type} (x : ∀ m : ℕ, ι → TorusSobolev m)
    (hcoeff : ∀ m i, (x m i).val = (x 1 i).val)
    (hbd : ∀ m, ∃ B : ℝ, ∀ i, ‖x m i‖ ≤ B)
    (hr : ∀ i, SpectralReality (x 1 i).val)
    (hs : ∀ i, SpectralSolenoidal (x 1 i).val)
    (hz : ∀ i, ∀ j : Fin 3, (x 1 i).val 0 j = 0) :
    IsCompact (closure (range (x 1))) ∧
      ∀ z ∈ closure (range (x 1)), ∃ a : SmoothDatum, datumFourierCoeff a.val = z.val := by
  constructor
  · obtain ⟨B, hb⟩ := hbd 2
    refine (torusSobolev_H2_H1_compact_closedBall B).of_isClosed_subset
      isClosed_closure (closure_mono ?_)
    rintro _ ⟨i, rfl⟩
    refine ⟨x 2 i, ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hb i
    · apply Subtype.ext
      exact (torusSobolevInclusion_coeff 1 (x 2 i)).trans (hcoeff 2 i)
  · intro z hcl
    obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
    have him : ∀ j : ℕ, ∃ i, x 1 i = y j := hy
    choose i hi using him
    have h1 : Tendsto (fun j => x 1 (i j)) atTop (𝓝 z) :=
      hlim.congr' (Eventually.of_forall fun j => (hi j).symm)
    have h0 : Tendsto (fun j => torusSobolevInclusion 0 (x 1 (i j))) atTop
        (𝓝 (torusSobolevInclusion 0 z)) :=
      ((torusSobolevInclusion 0).continuous.tendsto z).comp h1
    have hreal : SpectralReality z.val := by
      rw [← torusSobolevInclusion_coeff 0 z]
      apply torusSobolevH0_reality_of_tendsto h0
      exact Eventually.of_forall fun j => by
        rw [torusSobolevInclusion_coeff]
        exact hr (i j)
    have hsol : SpectralSolenoidal z.val := by
      rw [← torusSobolevInclusion_coeff 0 z]
      apply torusSobolevH0_solenoidal_of_tendsto h0
      exact Eventually.of_forall fun j => by
        rw [torusSobolevInclusion_coeff]
        exact hs (i j)
    have hzero : ∀ j : Fin 3, z.val 0 j = 0 := by
      rw [← torusSobolevInclusion_coeff 0 z]
      apply torusSobolevH0_zero_mode_of_tendsto h0
      exact Eventually.of_forall fun j => by
        rw [torusSobolevInclusion_coeff]
        exact hz (i j)
    have hall : ∀ m : ℕ, Memℓp (sobolevWeightedCoeff m z.val) 2 := by
      intro m
      obtain ⟨B, hb⟩ := hbd m
      have ht : ∀ k j, Tendsto (fun l => (x m (i l)).val k j) atTop (𝓝 (z.val k j)) := by
        intro k j
        simp only [hcoeff m]
        exact ((torusSobolevCoeff_continuous 1 k j).tendsto z).comp h1
      obtain ⟨hm, _⟩ := torusSobolev_limit_mem_and_norm_le m
        (fun j => x m (i j)) z.val B (fun j => hb (i j)) ht
      exact hm
    obtain ⟨ha, he⟩ := ALL_SOBOLEV_SMOOTH_PHYSICAL_REALIZATION z.val hall hreal hzero hsol
    exact ⟨⟨smoothFourierSynthesis z.val, ha⟩, he⟩

theorem initial_coeff (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (n : ℕ) :
    state ν hν a n 0 = cutoffCoeff (n+1) (datumFourierCoeff a.val) := by
  funext k i
  exact (canonicalFamily ν hν a n).initial k i

/-- The compact restart with a concrete coefficient identification on K.
No regularity assumption is used in this construction. -/
theorem compact_restart (ν : ℝ) (hν : 0 < ν) (R : ℝ) (hR : 0 < R) :
    ∃ P : CompactRestart ν hν R H1, Realized P := by
  classical
  obtain ⟨T, B, hT, hD, hM⟩ := smooth_slab ν hν R hR
  let I := {v : ℕ × SmoothDatum // canonicalD ν hν v.2 v.1 0 ≤ R ^ 2}
  let g := fun i : I => canonicalFamily ν hν i.val.2 i.val.1
  let x := fun (m : ℕ) (i : I) => (g i).sobolevState m T
  have hcoeff : ∀ m i, (x m i).val = (x 1 i).val := by
    intro m i
    exact ((g i).sobolevState_coeff m hT.le).trans ((g i).sobolevState_coeff 1 hT.le).symm
  have hbd : ∀ m, ∃ C : ℝ, ∀ i, ‖x m i‖ ≤ C := by
    intro m
    obtain ⟨M, hm⟩ := hM m
    exact ⟨M, fun i => hm i.val.1 i.val.2 i.property⟩
  obtain ⟨hK, hrep⟩ := close_states x hcoeff hbd
    (fun i => (g i).sobolevState_reality 1 T hT.le)
    (fun i => (g i).sobolevState_solenoidal 1 T hT.le)
    (fun i => (g i).sobolevState_zero_mode 1 T hT.le)
  let K := closure (range (x 1))
  have hall : ∀ z : H1, ∃ a : SmoothDatum, z ∈ K → datumFourierCoeff a.val = z.val := by
    intro z
    by_cases hz : z ∈ K
    · obtain ⟨a, ha⟩ := hrep z hz
      exact ⟨a, fun _ => ha⟩
    · exact ⟨⟨0, smoothSigmaZero_zero⟩, fun h => (hz h).elim⟩
  choose b hb using hall
  refine ⟨{ K := K, compact := hK, project := fun _ => b,
            overhead := max B 0 * R ^ 2 / (2 * ν ^ 4), short := ?_ }, ?_⟩
  · intro n a ha
    let i : I := ⟨(n, a), ha⟩
    let z := x 1 i
    have hz : z ∈ K := subset_closure (mem_range_self i)
    refine ⟨T, z, hT.le, hz, initial_cost ν hν a n hT.le ha (hD n a ha), ?_⟩
    intro t ht
    apply paid_split ν hν a (b z) n hT.le ht
    have hev : z.val = state ν hν a n T :=
      (canonicalFamily ν hν a n).sobolevState_coeff 1 hT.le
    rw [initial_coeff, hb z hz, hev]
    exact (canonicalFamily ν hν a n).cutoffCoeff_eq T hT.le
  · exact fun z hz _ => hb z hz

end T3Liouville.R89
end
