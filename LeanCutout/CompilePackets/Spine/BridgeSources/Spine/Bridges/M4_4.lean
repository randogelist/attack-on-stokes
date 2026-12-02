import Spine.Bridges.M4_3

/-! # M4.4 · GGH_NATIVE_HORIZON_ADAPTER

Scope. For a fixed datum a, take a cofinal family of finite horizons with native trajectories,
restriction preserving the equation and trace, and uniqueness on common intervals. The imported
physical gluing sources concern smooth periodic 3D data with normalized pressure.

Registered identity. If T_j→∞ and F_{T_j}(u_j)=E_{T_j}(a) for all j, then for j≤k and T_j≤T_k,
u_k|_[0,T_j]=u_j, and one global U satisfies U|_[0,T_j]=u_j.

Proof status in the dossier. Derived on the registered inputs. The gluing inference is
conditional on cofinal hits for this datum or on a matched periodic 3D crossing. Restriction,
local existence and a tail alone do not provide either global hypothesis.

Dossier: endpoints/subspines/M4.4.md
-/

namespace AttackOnStokes.Bridges.M4_4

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
  endpointRestart : ℝ → A → X → Prop
  extension : ℝ → X → Prop

variable {A X : Type*} (ctx : Context A X)

/-- Restriction preserves a physical hit and its same-datum uniqueness. Inputs:
initial_front_restrict, initial_classical_front_unique. -/
def step1 : Prop :=
  ∀ a s t u v, 0 < s → s ≤ t → ctx.hit s a u → ctx.hit t a v → ctx.restrict s v = u

/-- There is a unique global trajectory when hits for this datum exist on cofinal horizons. Inputs:
S1, initial_classical_front_unique. -/
def step2 : Prop :=
  ∀ a (T : ℕ → ℝ) (u : ℕ → X), (∀ n, 0 < T n) → Filter.Tendsto T Filter.atTop Filter.atTop → (∀ n,
    ctx.hit (T n) a (u n)) → ∃! U, ctx.globalSolution a U ∧ ∀ n, ctx.restrict (T n) U = u n

/-- Matching traces allow a local safe-order restart across an existing terminal trace. Inputs:
local_initial_classical_front_exists. -/
def step3 : Prop :=
  ∀ T a u, ctx.hit T a u → ctx.endpointRestart T a u → ∃ t, T < t ∧ ctx.extension t u

/-- On the original unforced unit T³, a certified prefix crossing the QFB cutoff can replace cofinal
hits. Inputs: finite_cap_tail_overlap_of_same_path_ae, finite_cap_gluing. -/
def step4 : Prop :=
  ∀ a u v, ctx.matchedPeriodicTail a u v → ctx.globalSolution a (ctx.glued u v)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  (∀ a (T : ℕ → ℝ) (u : ℕ → X), (∀ n, 0 < T n) → Filter.Tendsto T Filter.atTop Filter.atTop → (∀ n,
    ctx.hit (T n) a (u n)) → ∃ U, ctx.globalSolution a U ∧ ∀ n, ctx.restrict (T n) U = u n) ∧ step4
    ctx

end

end AttackOnStokes.Bridges.M4_4
