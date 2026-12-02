import Spine.Bridges.M3_1
import Spine.Bridges.M4_4

/-! # M3.2 · GGH_REGULARITY_HORIZON_COMPATIBILITY

Scope. At fixed a,ν obtain actual M3.1 graph hits on a cofinal sequence Tₙ→∞, with native
restriction and uniqueness. Alternatively obtain a prefix and an independently matching smooth
tail in the periodic 3D contract.

Registered identity. u|[0,T_n]=u_n for all n, or, on unit T³, U=u_front before η and U=u_tail
after η, with equality on their overlap.

Proof status in the dossier. Derived on the registered inputs. Either same-datum cofinal
availability or a cutoff-crossing classical front and its same-datum Leray–Hopf path supplies
the appropriate antecedent. The periodic tail theorem alone supplies no arbitrary-datum prefix.

Dossier: endpoints/subspines/M3.2.md
-/

namespace AttackOnStokes.Bridges.M3_2

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  hit : ℝ → A → X → Prop
  restrict : ℝ → X → X
  globalSolution : A → X → Prop
  matchedPeriodicTail : A → X → X → Prop
  glued : X → X → X

variable {A X : Type*} (ctx : Context A X)

/-- A cofinal same-datum family agrees on every common prefix. Inputs: initial_front_restrict,
initial_classical_front_unique. -/
def step1 : Prop :=
  ∀ a s t u v, 0 < s → s ≤ t → ctx.hit s a u → ctx.hit t a v → ctx.restrict s v = u

/-- Compatible compact prefixes define one global regular solution. Inputs: S1,
maximal_classical_front_exists_of_front. -/
def step2 : Prop :=
  ∀ a (T : ℕ → ℝ) (u : ℕ → X), (∀ n, 0 < T n) → Filter.Tendsto T Filter.atTop Filter.atTop → (∀ n,
    ctx.hit (T n) a (u n)) → ∃ U, ctx.globalSolution a U ∧ ∀ n, ctx.restrict (T n) U = u n

/-- A calibrated prefix and tail yield the same gluing conclusion. Inputs:
maximal_front_tail_gluing_of_leray_hopf. -/
def step3 : Prop :=
  ∀ a u v, ctx.matchedPeriodicTail a u v → ctx.globalSolution a (ctx.glued u v)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

open Set Filter

/-- Restrict a time-dependent field to its physical half-open prefix using one
fixed outside value. The field can carry velocity and normalized pressure together. -/
noncomputable def prefixOn {E : Type*} (zero : E) (T : ℝ) (u : ℝ → E) (t : ℝ) : E :=
  if t ∈ Ico 0 T then u t else zero

/-- Glue any cofinal family on the nonnegative time axis. Each compact prefix
gets its physical law from one of the supplied longer trajectories. -/
theorem cofinalGluing {E : Type*} (zero : E) (law : ℝ → (ℝ → E) → Prop)
    (restrictLaw : ∀ s t u, 0 < s → s ≤ t → law t u → law s u)
    (localLaw : ∀ s u v, 0 < s → law s u → EqOn u v (Ico 0 s) → law s v)
    (T : ℕ → ℝ) (u : ℕ → ℝ → E)
    (unbounded : Tendsto T atTop atTop) (front : ∀ n, law (T n) (u n))
    (agree : ∀ n m, EqOn (u n) (u m) (Ico 0 (min (T n) (T m)))) :
    ∃! U : ℝ → E, (∀ s, 0 < s → law s U) ∧ (∀ t < 0, U t = zero) ∧
      ∀ n, EqOn U (u n) (Ico 0 (T n)) := by
  classical
  have longer (r : ℝ) : ∃ n, r < T n := (unbounded.eventually_gt_atTop r).exists
  let pick (r : ℝ) := Classical.choose (longer r)
  have covers (r : ℝ) : r < T (pick r) := Classical.choose_spec (longer r)
  let U (r : ℝ) := if 0 ≤ r then u (pick r) r else zero
  have matchU (n : ℕ) : EqOn U (u n) (Ico 0 (T n)) := by
    intro r hr
    exact (if_pos hr.1).trans (agree (pick r) n ⟨hr.1, lt_min (covers r) hr.2⟩)
  refine ⟨U, ⟨?_, fun r hr => if_neg (not_le.mpr hr), matchU⟩, ?_⟩
  · intro s hs
    apply localLaw s (u (pick s)) U hs (restrictLaw s _ _ hs (covers s).le (front _))
    exact (matchU _).symm.mono (Ico_subset_Ico_right (covers s).le)
  · intro V hv
    funext r
    by_cases hr : 0 ≤ r
    · have hmem : r ∈ Ico 0 (T (pick r)) := ⟨hr, covers r⟩
      exact (hv.2.2 _ hmem).trans (matchU _ hmem).symm
    · exact (hv.2.1 r (lt_of_not_ge hr)).trans (if_neg hr).symm

end

end AttackOnStokes.Bridges.M3_2
