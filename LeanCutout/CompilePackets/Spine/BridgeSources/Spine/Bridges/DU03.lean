import Spine.Bridges.M3_2

/-! # DU03 · GGH_GLOBAL_BRANCH_ASSEMBLY

Scope. For the all-horizon route take exact finite-horizon solutions of the same ordinary
equation and datum on a cofinal family, with restriction and native uniqueness on overlaps. The
displayed source anchors implement periodic-classical interfaces. A QFB shortcut additionally
requires an independently supplied tail and compatible prefix at the fixed target horizon.

Registered identity. Compatible cofinal same-datum fronts ⇒ a global exact-datum solution; in
the scoped T³ route a same-datum matched tail and strict crossover also suffice.

Proof status in the dossier. Derived on the registered inputs. Periodic restriction, uniqueness
and strict tail gluing are local declarations. General domains and the required availability of
cofinal witnesses or a matched tail stay conditional.

Dossier: endpoints/subspines/DU03.md
-/

namespace AttackOnStokes.Bridges.DU03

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

/-- Cofinal compatible same-datum solutions define one global velocity. Inputs:
initial_front_restrict, initial_classical_front_unique. -/
def step1 : Prop :=
  ∀ a (T : ℕ → ℝ) (u : ℕ → X), (∀ n, 0 < T n) → Filter.Tendsto T Filter.atTop Filter.atTop → (∀ n,
    ctx.hit (T n) a (u n)) → (∀ i j, T i ≤ T j → ctx.restrict (T i) (u j) = u i) → ∃ U,
    ctx.globalSolution a U ∧ ∀ n, ctx.restrict (T n) U = u n

/-- One fixed, matched QFB tail can replace cofinal witnesses in the scoped periodic case. Inputs:
maximal_front_tail_gluing_of_leray_hopf. -/
def step2 : Prop :=
  ∀ a u v, ctx.matchedPeriodicTail a u v → ctx.globalSolution a (ctx.glued u v)

/-- The quantifiers for global coverage require this construction for each intended datum. Inputs:
S1, initial_front_eventual_canonical_enstrophy_bound. -/
def step3 : Prop :=
  (∀ a, (∃ (T : ℕ → ℝ) (u : ℕ → X), (∀ n, 0 < T n) ∧ Filter.Tendsto T Filter.atTop Filter.atTop ∧ (∀
    n, ctx.hit (T n) a (u n)) ∧ (∀ i j, T i ≤ T j → ctx.restrict (T i) (u j) = u i)) ∨ ∃ u v,
    ctx.matchedPeriodicTail a u v) → ∀ a, ∃ U, ctx.globalSolution a U

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx


/-- Use the same physical pair, restriction, and matched tail as the horizon
bridge. Quantify cofinal availability separately for each initial datum. -/
def ofHorizons (c : M3_2.Context A X) : Context A X where
  hit := c.hit
  restrict := c.restrict
  globalSolution := c.globalSolution
  matchedPeriodicTail := c.matchedPeriodicTail
  glued := c.glued

theorem ofCompatibleHorizons (c : M3_2.Context A X) (h : M3_2.conclusion c) :
    conclusion (ofHorizons c) := by
  refine ⟨fun a T u pos cof hits _ => h.2.1 a T u pos cof hits, h.2.2, ?_⟩
  intro available a
  obtain ⟨T, u, pos, cof, hits, _⟩ | ⟨u, v, matched⟩ := available a
  · obtain ⟨U,hU,_⟩ := h.2.1 a T u pos cof hits
    exact ⟨U,hU⟩
  · exact ⟨_,h.2.2 a u v matched⟩

end

end AttackOnStokes.Bridges.DU03
