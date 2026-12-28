import Ramanujanse.T3Liouville.Restart.main

/-! Native interface checks for the two attachments and their composition. -/
set_option autoImplicit false
open Filter SingularClosure MethbokeAddon.EhrenfestObstruction
open AttackOnStokes.XRegular
open scoped Topology
namespace T3Liouville

#check @R89.smooth_slab
#check @R89.state_restart
#check @R89.paid_split
#check @R89.slab_cost
#check @R89.initial_cost
#check @R89.H1
#check @R89.Realized
#check @R89.initial_coeff
#check @R89.compact_restart
#check @R89.slab_close
#check @R89.slab_stable
#check @R89.late_bound_of_pos
#check @R89.late_bound
#check @R89.uniform_tail
#check @R89.limit_of_windows
#check @R89.window_limit
#check @R89.moving_action
#check @R89.joint_of_realized
#check @nativeRestart
#check @R08_COMPACT_RESTART
#check @R09_JOINT
#check @UNIFORM_ACTION_OF_NSE_B_NATIVE
#check @CX_LIOUVILLE_OF_NSE_B_ALONE
#check @CX_LIOUVILLE_IFF_NSE_B_NATIVE

example (ν : ℝ) (hν : 0 < ν) (R : ℝ) (hR : 0 < R) :
    ∃ P : CompactRestart ν hν R (TorusSobolev 1),
      (∀ z ∈ P.K, ∀ n : ℕ, datumFourierCoeff (P.project n z).val = z.val) ∧
      (NSE_B ν → ∀ z ∈ P.K, ∃ L : ℝ,
        Tendsto (fun v : ℕ × TorusSobolev 1 => totalAction ν hν (P.project v.1 v.2) v.1)
          ((atTop : Filter ℕ) ×ˢ 𝓝[P.K] z) (𝓝 L)) :=
  ⟨nativeRestart ν hν R hR, R08_COMPACT_RESTART hν R hR, fun h => R09_JOINT hν h R hR⟩

example (ν : ℝ) (hν : 0 < ν) (h : NSE_B ν) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (a : SmoothDatum),
      canonicalD ν hν a n 0 ≤ R ^ 2 → totalAction ν hν a n ≤ C :=
  UNIFORM_ACTION_OF_NSE_B_NATIVE hν h R hR

example : ∀ ν : ℝ, 0 < ν → (CX_LIOUVILLE ν ↔ NSE_B ν) :=
  fun _ hν => CX_LIOUVILLE_IFF_NSE_B_NATIVE hν

end T3Liouville
