import Ramanujanse.T3Liouville.Spine.Restart
import MethbokeAddon.EhrenfestObstruction.Root

/-!
The static CX and its native consequences. The forward theorem takes only
finite-window approximation beyond the stated CX and positive viscosity.
The reverse theorem uses the compact restart and varying-data limit instead.
-/
noncomputable section
set_option autoImplicit false
open Set Filter SingularClosure
open MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
open scoped ENNReal
namespace T3Liouville

variable {ν : ℝ}

theorem CX_LIOUVILLE_IFF_UNIFORM_ACTION (hν : 0 < ν) (W : WindowApprox ν hν) :
    CX_LIOUVILLE ν ↔ UniformAction ν hν :=
  ⟨uniform_action_of_estimate W, estimate_of_uniform_action⟩

/-- At each fixed cutoff there is a uniform evaluation bound on the ball,
without either analytic attachment. The constant may depend on n. -/
theorem FIXED_CUTOFF_LIOUVILLE (hν : 0 < ν) (n : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (native ν).ball1 n R x →
      (native ν).BoundAt ν n R x C := by
  obtain ⟨B, hb⟩ := fixed_action_bound ν hν R n
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x hx
  obtain ⟨a, rfl⟩ := realize_phase ν hν (n := n) (x := x) hx.1
  apply bound_of_paid ν hν a n (ball1_to_ball0 ν hx)
  intro t ht
  exact (hb a hx.2 t ht).trans (le_max_left _ _)

/-- The native XRegular criterion needs just the QFB window per smooth
datum. The initial gradient bound is independent of the cutoff. -/
theorem NSE_B_OF_UNIFORM_ACTION (hν : 0 < ν) (hu : UniformAction ν hν) :
    NSE_B ν := by
  intro a ha
  let b : SmoothDatum := ⟨a, ha⟩
  obtain ⟨R, hR, hinit⟩ := initial_ball ν hν b
  obtain ⟨C, _, hc⟩ := hu R hR
  change Regular3 ν b.val
  apply (T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP ν hν b).mpr
  have hQ : 0 ≤ torusQFBWindow ν b := by
    rw [torusQFBWindow_eq]
    exact div_nonneg (sq_nonneg _) (by positivity)
  have hbound : ∀ n : ℕ, action (torusDensity ν hν b) (torusQFBWindow ν b) n ≤
      ENNReal.ofReal C := by
    intro n
    rw [← ofReal_paid ν hν b n (torusQFBWindow ν b) hQ]
    exact ENNReal.ofReal_le_ofReal
      ((paid_le_total ν hν b n (torusQFBWindow ν b) hQ).trans (hc n b (hinit n)))
  exact (iSup_le hbound).trans_lt ENNReal.ofReal_lt_top

theorem NSE_B_OF_CX_LIOUVILLE (hν : 0 < ν) (W : WindowApprox ν hν)
    (hc : CX_LIOUVILLE ν) : NSE_B ν :=
  NSE_B_OF_UNIFORM_ACTION hν (uniform_action_of_estimate W hc)

theorem CX_LIOUVILLE_OF_NSE_B (hν : 0 < ν) {H : Type} [TopologicalSpace H]
    (P : ∀ R : ℝ, 0 < R → CompactRestart ν hν R H)
    (hjoint : NSE_B ν → ∀ R : ℝ, ∀ hR : 0 < R, (P R hR).Joint)
    (hs : NSE_B ν) : CX_LIOUVILLE ν :=
  estimate_of_uniform_action (uniform_of_compact_restart P (hjoint hs))

/-- The two directions have disjoint analytic inputs. -/
theorem CX_LIOUVILLE_IFF_NSE_B (hν : 0 < ν) (W : WindowApprox ν hν)
    {H : Type} [TopologicalSpace H]
    (P : ∀ R : ℝ, 0 < R → CompactRestart ν hν R H)
    (hjoint : NSE_B ν → ∀ R : ℝ, ∀ hR : 0 < R, (P R hR).Joint) :
    CX_LIOUVILLE ν ↔ NSE_B ν :=
  ⟨NSE_B_OF_CX_LIOUVILLE hν W, CX_LIOUVILLE_OF_NSE_B hν P hjoint⟩

theorem SCB_NOT_CX_LIOUVILLE (hν : 0 < ν) (W : WindowApprox ν hν)
    (hs : StoppedCommutatorBound ν) : ¬ CX_LIOUVILLE ν :=
  fun hc => EHRENFEST_OBSTRUCTION ν hν hs (NSE_B_OF_CX_LIOUVILLE hν W hc)

/-- Each finite prefix is bounded, so the countertests occur beyond
every prescribed cutoff. No approximation input enters this implication. -/
theorem LIOUVILLE_COFINAL_COUNTERTEST (hν : 0 < ν) (h : ¬ CX_LIOUVILLE ν) :
    ∃ R : ℝ, 0 < R ∧ ∀ (m : ℕ) (C : ℝ),
      ∃ (n : ℕ) (x : FourierCoeff) (p : Poly Axis), m ≤ n ∧
        (native ν).ball1 n R x ∧ (native ν).UnitTest ν n R p ∧
          C < |p.eval (readAxis x)| := by
  obtain ⟨R, hR, hbad⟩ := LIOUVILLE_COUNTERTEST hν h
  refine ⟨R, hR, ?_⟩
  intro m
  induction m with
  | zero =>
    intro C
    obtain ⟨n, x, p, hx, hp, he⟩ := hbad C
    exact ⟨n, x, p, Nat.zero_le _, hx, hp, he⟩
  | succ m ih =>
    intro C
    obtain ⟨B, _, hb⟩ := FIXED_CUTOFF_LIOUVILLE hν m R
    obtain ⟨n, x, p, hn, hx, hp, he⟩ := ih (max C B)
    rcases lt_or_eq_of_le hn with hlt | heq
    · exact ⟨n, x, p, Nat.succ_le_of_lt hlt, hx, hp, (le_max_left _ _).trans_lt he⟩
    · subst n
      exact ((not_lt_of_ge (hb x hx p hp)) ((le_max_right C B).trans_lt he)).elim

end T3Liouville
end
