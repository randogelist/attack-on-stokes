import Ramanujanse.T3Liouville.Spine.Total
import Ramanujanse.T3Liouville.Spine.Uniform

/-! Compact restart at a nonnegative time. Only the states selected at restart
have to lie in the compact set. The cost of the initial segment is bounded
separately. The tail is the actual total Galerkin payment. -/
noncomputable section
set_option autoImplicit false
open Set Filter SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped Topology
namespace T3Liouville

def UniformAction (ν : ℝ) (hν : 0 < ν) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (a : SmoothDatum),
    canonicalD ν hν a n 0 ≤ R ^ 2 → totalAction ν hν a n ≤ C

theorem estimate_of_uniform_action {ν : ℝ} {hν : 0 < ν}
    (hu : UniformAction ν hν) : CX_LIOUVILLE ν := by
  apply ((native ν).estimate_iff_unit hν).mpr
  intro R hR
  obtain ⟨C, hC, hb⟩ := hu R hR
  refine ⟨C, hC, ?_⟩
  intro n x hx
  obtain ⟨a, rfl⟩ := realize_phase ν hν (n := n) (x := x) hx.1
  apply bound_of_paid ν hν a n (ball1_to_ball0 ν hx)
  intro t ht
  exact (paid_le_total ν hν a n t ht).trans (hb n a hx.2)

theorem uniform_action_of_estimate {ν : ℝ} {hν : 0 < ν}
    (W : WindowApprox ν hν) (hc : CX_LIOUVILLE ν) : UniformAction ν hν := by
  intro R hR
  obtain ⟨C, hC, hb⟩ := (native ν).unit_of_estimate hc R hR
  refine ⟨C, hC, ?_⟩
  intro n a ha
  have hx : (native ν).ball1 n R (state ν hν a n 0) :=
    ⟨state_phase ν hν a n 0 le_rfl, ha⟩
  exact total_le_of_payments ν hν a n
    (paid_le_of_bound W a n hR (ball1_to_ball0 ν hx) hC (hb n _ hx))

/-- The intended H is the strong H¹ space. Projecting the restart state
at n+1 produces a smooth representative for its canonical tail. -/
structure CompactRestart (ν : ℝ) (hν : 0 < ν) (R : ℝ)
    (H : Type) [TopologicalSpace H] where
  K : Set H
  compact : IsCompact K
  project : ℕ → H → SmoothDatum
  overhead : ℝ
  short : ∀ (n : ℕ) (a : SmoothDatum), canonicalD ν hν a n 0 ≤ R ^ 2 →
    ∃ (s : ℝ) (z : H), 0 ≤ s ∧ z ∈ K ∧ paid ν hν a n s ≤ overhead ∧
      ∀ t : ℝ, s ≤ t →
        paid ν hν a n t = paid ν hν a n s + paid ν hν (project n z) n (t - s)

/-- The only varying-data limit needed on the compact set. The index and
the H¹ state vary jointly. Convergence just at each fixed z would be weaker. -/
def CompactRestart.Joint {ν R : ℝ} {hν : 0 < ν} {H : Type} [TopologicalSpace H]
    (P : CompactRestart ν hν R H) : Prop :=
  ∀ z ∈ P.K, ∃ L : ℝ,
    Tendsto (fun u : ℕ × H => totalAction ν hν (P.project u.1 u.2) u.1)
      ((atTop : Filter ℕ) ×ˢ 𝓝[P.K] z) (𝓝 L)

def CompactRestart.asRestart {ν R : ℝ} {hν : 0 < ν} {H : Type} [TopologicalSpace H]
    (P : CompactRestart ν hν R H) (hj : P.Joint) :
    Restart H SmoothDatum (fun n a => canonicalD ν hν a n 0 ≤ R ^ 2)
      (fun n a => totalAction ν hν a n) where
  K := P.K
  compact := P.compact
  overhead := P.overhead
  tail := fun n z => totalAction ν hν (P.project n z) n
  fixed := by
    intro n
    obtain ⟨B, hB⟩ := fixed_action_bound ν hν R n
    exact ⟨B, fun a ha => total_le_of_payments ν hν a n (hB a ha)⟩
  split := by
    intro n a ha
    obtain ⟨s, z, hs, hz, hcost, heq⟩ := P.short n a ha
    refine ⟨z, hz, total_le_of_payments ν hν a n ?_⟩
    intro t _
    rcases le_total t s with hts | hst
    · exact ((paid_mono ν hν a n hts hs).trans hcost).trans
        (le_add_of_nonneg_right (total_nonneg ν hν (P.project n z) n))
    · rw [heq t hst]
      exact add_le_add hcost
        (paid_le_total ν hν (P.project n z) n (t - s) (sub_nonneg.mpr hst))
  joint := hj

theorem uniform_of_compact_restart {ν : ℝ} {hν : 0 < ν}
    {H : Type} [TopologicalSpace H]
    (P : ∀ R : ℝ, 0 < R → CompactRestart ν hν R H)
    (hj : ∀ R : ℝ, ∀ hR : 0 < R, (P R hR).Joint) : UniformAction ν hν := by
  intro R hR
  obtain ⟨C, hC⟩ := ((P R hR).asRestart (hj R hR)).uniform
  exact ⟨max C 0, le_max_right _ _, fun n a ha =>
    (hC n a ha).trans (le_max_left _ _)⟩

end T3Liouville
end
