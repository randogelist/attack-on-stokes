import Mathlib

/-!
# Periodic continuation and residual histories, BX12 and BX14–BX18

This file separates the analytic inputs in `Window.Model` from their consequences.
The history argument always lives at unit time. At index n, `some r` prescribes
the rescaled D_{n+1} r and `none` prescribes zero. Prefixes use the restriction
of that same force. The forced lift has free final trace and no symmetry condition.

The periodic Sobolev instantiation is a separate obligation. In particular no
existence for all unforced data and no exceptional-mass estimate are assumed.
-/

noncomputable section
namespace GGHResidualCH.Window

open Set
set_option autoImplicit false

/-- BX12. A countable exception cannot contain any nonempty singular orbit.
The periodic instantiation uses an injective phase arc of the translations. -/
theorem bx12 {S : Type} (R D : Set S) (hD : D.Countable)
    (horbit : ∀ a ∉ R, ∃ f : ℝ → S, Function.Injective f ∧ ∀ x, f x ∉ R) :
    Dᶜ ⊆ R ↔ R = univ := by
  constructor
  · intro h
    apply Set.Subset.antisymm (subset_univ _)
    intro a _
    by_contra ha
    obtain ⟨f, hf, hout⟩ := horbit a ha
    have hc : (range f).Countable := by
      apply hD.mono
      rintro _ ⟨x, rfl⟩
      by_contra hx
      exact hout x (h hx)
    have hle := Cardinal.le_aleph0_iff_set_countable.mpr hc
    rw [Cardinal.mk_range_eq f hf, Cardinal.mk_real] at hle
    exact Cardinal.aleph0_lt_aleph_one.not_ge
      (Cardinal.aleph_one_le_continuum.trans hle)
  · intro h
    rw [h]
    exact subset_univ _

def horizon (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Both directions of the same perturbation with squared force size m. -/
def Switch {F : Type} (r : F) (i j : Option F) : Prop :=
  (i = none ∧ j = some r) ∨ (i = some r ∧ j = none)

def boundQ (C t energy m : ℝ) : ℝ :=
  (C * m) * Real.exp (C * (t + energy))

/-- BX14. Young absorption in the difference equation. Here d is the
derivative of w² and g, H, w, b denote the four norms in the paired estimate.
The two numerical hypotheses hold for C = (6/ν) max(1,4K²). -/
theorem difference_absorb {ν K C d g H w b : ℝ} (hν : 0 < ν)
    (hC : 6 ≤ C * ν) (hK : 24 * K^2 ≤ C * ν)
    (h : d/2 + ν/2 * b^2 ≤ (g + 2*K*H*w + K*w^2) * b) :
    d + ν/2 * b^2 ≤ C * (g^2 + (H^2 + w^2) * w^2) := by
  let x := g + 2*K*H*w + K*w^2
  have h₀ : d/2 + ν/2 * b^2 ≤ x * b := h
  have h₁ : ν * (d + ν/2 * b^2) ≤ 2 * x^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h₀ hν.le, sq_nonneg (ν*b - 2*x)]
  have h₂ : 2 * x^2 ≤ 6*g^2 + 24*K^2*(H*w)^2 + 6*K^2*(w^2)^2 := by
    unfold x
    nlinarith only [sq_nonneg (g - 2*K*H*w), sq_nonneg (g - K*w^2),
      sq_nonneg (2*K*H*w - K*w^2)]
  have hw : 6 * K^2 ≤ C * ν := by nlinarith only [hK, sq_nonneg K]
  apply (mul_le_mul_iff_right₀ hν).mp
  nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_right hC (sq_nonneg g),
    mul_le_mul_of_nonneg_right hK (sq_nonneg (H*w)),
    mul_le_mul_of_nonneg_right hw (sq_nonneg (w^2))]

/-- BX15. The sharp scalar Young inequality for the paired unforced
estimate. Write b² for the higher Sobolev norm and x for the product of
the Sobolev constant, the critical norm and the square root of the lower
Sobolev norm. The left side retains the viscosity factor ν³. -/
theorem quartic_absorb {ν d x b : ℝ} (hν : 0 < ν)
    (h : d/2 + ν/2 * b^4 ≤ x * b^3) :
    ν^3 * (d + ν/2 * b^4) ≤ (27/2) * x^4 := by
  have hs : 0 ≤ (ν*b - 3*x)^2 * ((ν*b + x)^2 + 2*x^2) := by positivity
  nlinarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hν.le 3), hs]

/-- The assumptions are estimates on existing paths and local comparisons.
`stop` compares a trial path to the reference until the first unit exit
or the end of the interval. `err` measures squared supremum distance on their
common interval. `peak` is the maximum of squared H^s norm, `energy` its integral,
and `action` is the physical fourth-power action. `mass` is squared force norm.
A failed unforced cut is allowed throughout. -/
structure Model (S F : Type) (budget : F → ℝ) where
  Path : Type
  lift : S → ℕ → ℝ → Option F → Path → Prop
  stop : S → ℕ → ℝ → Option F → Path → Path → Prop
  err : Path → Path → ℝ
  energy : Path → ℝ
  action : Path → ℝ
  peak : Path → ℝ
  base : S → ℝ
  mass : ℕ → F → ℝ
  C : ℝ
  Cpos : 0 < C
  nonneg : ∀ r, 0 ≤ budget r
  mass_nonneg : ∀ n r, 0 ≤ mass n r
  dilation : ∀ n r, mass n r ≤ horizon n * (budget r) ^ 2
  unique : ∀ a n t i v w, lift a n t i v → lift a n t i w → w = v
  restrict : ∀ a n i v t, lift a n (horizon n) i v → 0 < t → t ≤ horizon n →
    ∃ w, lift a n t i w ∧ action w ≤ action v
  trial : ∀ a n t i j v r, 0 < t → t ≤ horizon n → lift a n t i v →
    Switch r i j → ∃ w, stop a n t j v w
  gronwall : ∀ a n t i j v w r, 0 < t → t ≤ horizon n → lift a n t i v →
    Switch r i j → stop a n t j v w →
    err v w ≤ boundQ C t (energy v) (mass n r)
  first_exit : ∀ a n t j v w, stop a n t j v w → ¬ lift a n t j w → 1 ≤ err v w
  action_modulus : ∀ a n t v, lift a n t none v → ∀ ε : ℝ, 0 < ε →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r w, lift a n t (some r) w → err v w < ρ →
      |action w - action v| < ε
  energy_bound : ∀ a n t r v w, lift a n t none v → lift a n t (some r) w →
    err v w < 1 → energy w ≤ 2 * energy v + 2 * t
  peak_bound : ∀ a n t v, lift a n t none v →
    peak v ≤ Real.exp (base a + C * action v)
  restart : ∀ a n B, (∀ t, 0 < t → t ≤ horizon n →
    ∀ v, lift a n t none v → peak v ≤ B) → ∃ v, lift a n (horizon n) none v

variable {S F : Type} {budget : F → ℝ}

def Accum (budget : F → ℝ) (Γ : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r ∈ Γ, budget r < ε

def Tails (budget : F → ℝ) (Γ : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ {r | r ∈ Γ ∧ budget r < ε}.Countable

theorem tails_accum {Γ : Set F} (h : Tails budget Γ) : Accum budget Γ := by
  intro ε hε
  by_contra hn
  apply h ε hε
  apply (countable_empty : (∅ : Set F).Countable).mono
  intro r hr
  exact (hn ⟨r, hr.1, hr.2⟩).elim

variable (P : Model S F budget)

def Survives (a : S) (n : ℕ) : Prop := ∃ v, P.lift a n (horizon n) none v
def Regular (a : S) : Prop := ∀ n, Survives P a n

/-- Relation form of J ≤ M. A missing lift never satisfies it. -/
def AtMost (a : S) (n : ℕ) (r : F) (M : ℝ) : Prop :=
  ∃ v, P.lift a n (horizon n) (some r) v ∧ P.action v ≤ M

/-- Relation form of J > M. A missing lift always satisfies it. -/
def Above (a : S) (n : ℕ) (r : F) (M : ℝ) : Prop :=
  ∀ v, P.lift a n (horizon n) (some r) v → M < P.action v

theorem above_iff (a : S) (n : ℕ) (r : F) (M : ℝ) :
    Above P a n r M ↔ ¬ AtMost P a n r M := by
  constructor
  · rintro h ⟨v, hv, hl⟩
    exact (h v hv).not_ge hl
  · intro h v hv
    exact lt_of_not_ge (fun hl => h ⟨v, hv, hl⟩)

/-- Equation (17), expressed in terms of actual graph lifts alone. -/
def Diverges (Γ : Set F) (a : S) (n : ℕ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧
    ∀ r ∈ Γ, budget r < δ → Above P a n r M

def Res (Γ : Set F) : Set S := {a | ∃ n, Diverges P Γ a n}

def BoundedTails (Γ : Set F) (a : S) : Prop :=
  ∀ n : ℕ, ∃ M : ℝ, ∀ ε : ℝ, 0 < ε →
    ¬ {r | r ∈ Γ ∧ budget r < ε ∧ AtMost P a n r M}.Countable

theorem horizon_pos (n : ℕ) : 0 < horizon n := by
  unfold horizon
  positivity

/-- BX14. No first exit can occur below the quantitative threshold. -/
theorem bx14 {a : S} {n : ℕ} {t : ℝ} {i j : Option F} {v : P.Path} {r : F}
    (ht : 0 < t) (hn : t ≤ horizon n) (hv : P.lift a n t i v)
    (hs : Switch r i j) (hq : boundQ P.C t (P.energy v) (P.mass n r) < 1) :
    ∃ w, P.lift a n t j w ∧ P.err v w ≤ boundQ P.C t (P.energy v) (P.mass n r) := by
  obtain ⟨w, hw⟩ := P.trial a n t i j v r ht hn hv hs
  have he := P.gronwall a n t i j v w r ht hn hv hs hw
  refine ⟨w, ?_, he⟩
  by_contra h
  exact (he.trans_lt hq).not_ge (P.first_exit a n t j v w hw h)

/-- The radius depends on the horizon, energy bound and desired error only. -/
theorem small_Q (n : ℕ) (t E ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : F, budget r < δ →
      boundQ P.C t E (P.mass n r) < ε := by
  let k := P.C * horizon n * Real.exp (P.C * (t + E))
  have hk : 0 < k := mul_pos (mul_pos P.Cpos (horizon_pos n)) (Real.exp_pos _)
  refine ⟨min 1 (ε / k), lt_min zero_lt_one (div_pos hε hk), ?_⟩
  intro r hr
  have h1 := lt_of_lt_of_le hr (min_le_left _ _)
  have h2 := lt_of_lt_of_le hr (min_le_right _ _)
  have hs : (budget r)^2 ≤ budget r := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left h1.le (P.nonneg r)).trans (mul_one _).le
  calc
    _ ≤ P.C * (horizon n * (budget r)^2) * Real.exp (P.C * (t + E)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (P.dilation n r) P.Cpos.le) (Real.exp_pos _).le
    _ = (budget r)^2 * k := by unfold k; ring
    _ ≤ budget r * k := mul_le_mul_of_nonneg_right hs hk.le
    _ < ε := (lt_div_iff₀ hk).mp h2

/-- BX15, finite case of (20), also valid on every surviving prefix. -/
theorem bx15_finite {a : S} {n : ℕ} {t : ℝ} {v : P.Path}
    (ht : 0 < t) (hn : t ≤ horizon n) (hv : P.lift a n t none v)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : F, budget r < δ →
      ∃ w, P.lift a n t (some r) w ∧ |P.action w - P.action v| < ε := by
  obtain ⟨ρ, hρ, hm⟩ := P.action_modulus a n t v hv ε hε
  obtain ⟨δ, hd, hs⟩ := small_Q P n t (P.energy v) (min 1 ρ) (lt_min zero_lt_one hρ)
  refine ⟨δ, hd, ?_⟩
  intro r hr
  have hq := hs r hr
  obtain ⟨w, hw, he⟩ := bx14 P ht hn hv
    (show Switch r none (some r) from Or.inl ⟨rfl, rfl⟩)
    (lt_of_lt_of_le hq (min_le_left _ _))
  exact ⟨w, hw, hm r w hw (he.trans_lt (lt_of_lt_of_le hq (min_le_right _ _)))⟩

/-- The improper action is finite precisely when all existing prefix actions
are bounded. A uniform bound propagates through the endpoint by restart. -/
theorem bx15_prefix (a : S) (n : ℕ) :
    Survives P a n ↔ ∃ M : ℝ, ∀ t, 0 < t → t ≤ horizon n →
      ∀ v, P.lift a n t none v → P.action v ≤ M := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨P.action v, ?_⟩
    intro t ht hn w hw
    obtain ⟨u, hu, hlu⟩ := P.restrict a n none v t hv ht hn
    rw [P.unique a n t none u w hu hw]
    exact hlu
  · rintro ⟨M, hM⟩
    apply P.restart a n (Real.exp (P.base a + P.C * M))
    intro t ht hn v hv
    exact (P.peak_bound a n t v hv).trans (Real.exp_le_exp.mpr
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM t ht hn v hv) P.Cpos.le)))

/-- BX15, divergent case of (20), including failure at the terminal time. -/
theorem bx15_infinite {a : S} {n : ℕ} (h : ¬ Survives P a n)
    (M : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ r : F, budget r < δ → Above P a n r M := by
  have hp : ∃ t, 0 < t ∧ t ≤ horizon n ∧
      ∃ v, P.lift a n t none v ∧ M + 1 < P.action v := by
    by_contra hb
    apply h
    apply (bx15_prefix P a n).mpr
    refine ⟨M + 1, ?_⟩
    intro t ht hn v hv
    exact le_of_not_gt (fun hm => hb ⟨t, ht, hn, v, hv, hm⟩)
  obtain ⟨t, ht, hn, v, hv, hm⟩ := hp
  obtain ⟨δ, hd, hs⟩ := bx15_finite P ht hn hv 1 zero_lt_one
  refine ⟨δ, hd, ?_⟩
  intro r hr u hu
  obtain ⟨w, hw, he⟩ := hs r hr
  obtain ⟨z, hz, hl⟩ := P.restrict a n (some r) u t hu ht hn
  rw [P.unique a n t (some r) w z hw hz] at hl
  linarith only [hm, hl, (abs_lt.mp he).1]

theorem uniform_cut {a : S} {n : ℕ} (h : Survives P a n) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ r : F, budget r < δ → AtMost P a n r M := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨δ, hd, hs⟩ := bx15_finite P (horizon_pos n) le_rfl hv 1 zero_lt_one
  refine ⟨max (P.action v + 1) 1, δ, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hd, ?_⟩
  intro r hr
  obtain ⟨w, hw, he⟩ := hs r hr
  refine ⟨w, hw, le_trans ?_ (le_max_left _ _)⟩
  linarith only [(abs_lt.mp he).2]

theorem divergence_iff {Γ : Set F} (hΓ : Accum budget Γ) (a : S) (n : ℕ) :
    Diverges P Γ a n ↔ ¬ Survives P a n := by
  constructor
  · intro h hs
    obtain ⟨M, δ, hm, hd, hu⟩ := uniform_cut P hs
    obtain ⟨η, he, hl⟩ := h M hm
    obtain ⟨r, hr, hb⟩ := hΓ (min δ η) (lt_min hd he)
    exact (above_iff P a n r M).mp (hl r hr (lt_of_lt_of_le hb (min_le_right _ _)))
      (hu r (lt_of_lt_of_le hb (min_le_left _ _)))
  · intro h M _
    obtain ⟨δ, hd, hs⟩ := bx15_infinite P h M
    exact ⟨δ, hd, fun r _ => hs r⟩

/-- BX16. The complement only refers to the forced graph on the left. -/
theorem bx16 {Γ : Set F} (hΓ : Accum budget Γ) :
    (Res P Γ)ᶜ = {a | Regular P a} := by
  ext a
  change (¬ ∃ n, Diverges P Γ a n) ↔ ∀ n, Survives P a n
  constructor
  · intro h n
    by_contra hn
    exact h ⟨n, (divergence_iff P hΓ a n).mpr hn⟩
  · rintro h ⟨n, hn⟩
    exact (divergence_iff P hΓ a n).mp hn (h n)

/-- An adapter to selected global traces, using the separate unforced
identification of those traces with survival at every finite horizon. -/
theorem bx16_selected {Γ : Set F} (hΓ : Accum budget Γ)
    (admitted : Set S) (attach : ∀ a, a ∈ admitted ↔ ∀ n, Survives P a n) :
    (Res P Γ)ᶜ = admitted := by
  rw [bx16 P hΓ]
  ext a
  exact (attach a).symm

theorem independent {Γ Δ : Set F} (hΓ : Accum budget Γ) (hΔ : Accum budget Δ) :
    Res P Γ = Res P Δ := by
  ext a
  change (∃ n, Diverges P Γ a n) ↔ ∃ n, Diverges P Δ a n
  exact exists_congr fun n =>
    (divergence_iff P hΓ a n).trans (divergence_iff P hΔ a n).symm

/-- The uniform action bound can be tested on a single vanishing sequence
at each horizon. Different horizons can use different sequences. -/
theorem bx16_sequence {Γ : Set F} (hΓ : Accum budget Γ) (a : S) :
    Regular P a ↔ ∀ n, ∃ M : ℝ, ∃ g : ℕ → F, (∀ k, g k ∈ Γ ∧ AtMost P a n (g k) M) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, budget (g k) < ε := by
  constructor
  · intro h n
    obtain ⟨M, δ, _, hd, hu⟩ := uniform_cut P (h n)
    have hsmall (k : ℕ) := hΓ (min δ (1 / horizon k))
      (lt_min hd (one_div_pos.mpr (horizon_pos k)))
    choose g hg hb using hsmall
    refine ⟨M, g, fun k => ⟨hg k, hu _ (lt_of_lt_of_le (hb k) (min_le_left _ _))⟩, ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, ?_⟩
    intro k hk
    refine lt_trans (lt_of_lt_of_le (hb k) (min_le_right _ _)) ?_
    have hcast : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hkn : 1 / ε < horizon k := by unfold horizon; linarith
    apply (div_lt_iff₀ (horizon_pos k)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hkn
  · intro h n
    obtain ⟨M, g, hg, hb⟩ := h n
    by_contra hn
    obtain ⟨δ, hd, hu⟩ := bx15_infinite P hn M
    obtain ⟨N, hN⟩ := hb δ hd
    exact (above_iff P a n (g N) M).mp (hu _ (hN N le_rfl)) (hg N).2

/-- BX17. Reverse the perturbation, prescribing zero instead of D_T r. -/
theorem reverse_Q {a : S} {n : ℕ} {r : F} {v : P.Path}
    (hv : P.lift a n (horizon n) (some r) v)
    (hq : boundQ P.C (horizon n) (P.energy v) (P.mass n r) < 1) :
    Survives P a n := by
  obtain ⟨w, hw, _⟩ := bx14 P (horizon_pos n) le_rfl hv
    (show Switch r (some r) none from Or.inr ⟨rfl, rfl⟩) hq
  exact ⟨w, hw⟩

theorem bx17 {Γ : Set F} (hΓ : Accum budget Γ) (a : S) (n : ℕ) :
    Survives P a n ↔ ∃ r ∈ Γ, ∃ v, P.lift a n (horizon n) (some r) v ∧
      boundQ P.C (horizon n) (P.energy v) (P.mass n r) < 1 := by
  constructor
  · rintro ⟨v, hv⟩
    let E := 2 * P.energy v + 2 * horizon n
    obtain ⟨δ, hd, hs⟩ := small_Q P n (horizon n) (P.energy v) 1 zero_lt_one
    obtain ⟨η, he, hu⟩ := small_Q P n (horizon n) E 1 zero_lt_one
    obtain ⟨r, hr, hb⟩ := hΓ (min δ η) (lt_min hd he)
    have hq := hs r (lt_of_lt_of_le hb (min_le_left _ _))
    obtain ⟨w, hw, hwq⟩ := bx14 P (horizon_pos n) le_rfl hv
      (show Switch r none (some r) from Or.inl ⟨rfl, rfl⟩) hq
    have hE : P.energy w ≤ E := P.energy_bound a n (horizon n) r v w hv hw (hwq.trans_lt hq)
    refine ⟨r, hr, w, hw, ?_⟩
    refine lt_of_le_of_lt ?_ (hu r (lt_of_lt_of_le hb (min_le_right _ _)))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hE) P.Cpos.le))
      (mul_nonneg P.Cpos.le (P.mass_nonneg n r))
  · rintro ⟨r, _, v, hv, hq⟩
    exact reverse_Q P hv hq

/-- Quantitative lower bound (23) on any full forced lift after failure. -/
theorem bx17_log {a : S} {n : ℕ} {r : F} {v : P.Path}
    (h : ¬ Survives P a n) (hv : P.lift a n (horizon n) (some r) v)
    (hm : 0 < P.mass n r) :
    Real.log (1 / (P.C * P.mass n r)) / P.C - horizon n ≤ P.energy v := by
  have hq : 1 ≤ boundQ P.C (horizon n) (P.energy v) (P.mass n r) :=
    le_of_not_gt (fun hl => h (reverse_Q P hv hl))
  have hp := mul_pos P.Cpos hm
  have hr : 1 / (P.C * P.mass n r) ≤ Real.exp (P.C * (horizon n + P.energy v)) := by
    apply (div_le_iff₀ hp).mpr
    rw [mul_comm (Real.exp (P.C * (horizon n + P.energy v))) (P.C * P.mass n r)]
    exact hq
  have hl := Real.log_le_log (one_div_pos.mpr hp) hr
  rw [Real.log_exp] at hl
  have hx : Real.log (1 / (P.C * P.mass n r)) / P.C ≤ horizon n + P.energy v := by
    apply (div_le_iff₀ P.Cpos).mpr
    rw [mul_comm (horizon n + P.energy v) P.C]
    exact hl
  linarith only [hx]

/-- BX18. The countable point evaluations and CH belong to the separate
construction of Γ. Here the uncountable small tails survive bounded lifting
precisely on the regularity domain. -/
theorem bx18 {Γ : Set F} (hΓ : Tails budget Γ) (a : S) :
    Regular P a ↔ BoundedTails P Γ a := by
  constructor
  · intro h n
    obtain ⟨M, δ, _, hd, hu⟩ := uniform_cut P (h n)
    refine ⟨M, ?_⟩
    intro ε hε hc
    apply hΓ (min ε δ) (lt_min hε hd)
    apply hc.mono
    rintro r ⟨hr, hb⟩
    exact ⟨hr, lt_of_lt_of_le hb (min_le_left _ _), hu _ (lt_of_lt_of_le hb (min_le_right _ _))⟩
  · intro h n
    obtain ⟨M, hm⟩ := h n
    by_contra hn
    obtain ⟨δ, hd, hu⟩ := bx15_infinite P hn M
    apply hm δ hd
    apply (countable_empty : (∅ : Set F).Countable).mono
    rintro r ⟨_, hb, hl⟩
    exact ((above_iff P a n r M).mp (hu r hb) hl).elim

end GGHResidualCH.Window
end
