import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Hardy
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Penalty
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Gram
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The finite matrix from the ordinary Laguerre shift, (81) and (82).
The norm and coefficient identifications in Rows are explicit hypotheses.
They are separated from the arithmetic smallness condition. -/
set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open OverflowResidueRH Filter
open scoped Topology

def fractional (y : ℝ) : ℝ := Int.fract (Real.exp y)

/-- On the integration interval the Volterra operator sees only earlier values.
There is no need to evaluate the truncated vector past the upper endpoint. -/
def shifted : ℕ → ℝ → ℝ
  | 0 => fractional
  | k+1 => fun y => shifted k y - ∫ v in (0:ℝ)..y, shifted k v

def ordinaryLaguerre (n : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1),
    (-1 : ℝ)^j * (n.choose j : ℝ) * y^j / (j.factorial : ℝ)

def lag (N : ℕ) : ℕ → ℝ
  | 0 => 1 + ∫ y in (0:ℝ)..Real.log ((N : ℝ)^4),
      (fractional y)^2 * Real.exp (-y)
  | k+1 => ∫ y in (0:ℝ)..Real.log ((N : ℝ)^4),
      fractional y * (shifted (k+1) y - ordinaryLaguerre k y) * Real.exp (-y)

def finiteGramX (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => lag N ((i.val - j.val) + (j.val - i.val))

theorem finiteGramX_symm (N : ℕ) (i j : Fin N) :
    finiteGramX N i j = finiteGramX N j i := by
  change lag N ((i.val-j.val)+(j.val-i.val)) = lag N ((j.val-i.val)+(i.val-j.val))
  rw [Nat.add_comm]

/-- At N=0 we choose a harmless extension for limits over the naturals. -/
def defect (N : ℕ) : ℝ :=
  if hn : 0 < N then
    1 - (gramShift (finiteGramX N) (3 / (N:ℝ)))⁻¹ ⟨0,hn⟩ ⟨0,hn⟩
  else 1

def SmallGrams : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ defect N < ε

theorem smallGrams_of_limit (h : Tendsto defect atTop (𝓝 0)) : SmallGrams := by
  intro ε hε
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (h.eventually (gt_mem_nhds hε))).exists
  exact ⟨n, hn, he⟩

variable {N : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

def combine (U : Fin N → H) (q : Fin N → ℝ) : H :=
  ∑ i, (q i : ℂ) • U i

/-- Uᵢ = zⁱ F and Vᵢ = zⁱ F_{N⁴}. All clauses refer to the same two
families. No spectral nonvanishing or small-defect conclusion is a field. -/
structure Rows (hn : 0 < N) (U V : Fin N → H) : Prop where
  full : ∀ i, ‖U i‖^2 ≤ 2
  finite : ∀ i, ‖V i‖^2 ≤ 2
  tail : ∀ i, (N:ℝ)^4 * ‖U i - V i‖^2 ≤ 1
  gram : ∀ q : Fin N → ℝ, ‖combine V q‖^2 = gramForm (finiteGramX N) q q
  constant : ∀ q : Fin N → ℝ, (q ⟨0,hn⟩)^2 ≤ ‖combine V q‖^2
  coeff : ∀ q : Fin N → ℝ, ∃ c : ℕ → ℂ, c 0 = (q ⟨0,hn⟩ : ℂ) ∧
    HasSum (fun n => ‖c n‖^2) (‖combine U q‖^2) ∧
    ∀ s : ℂ, 1/2 < s.re →
      HasSum (fun n => c n * ((s-1)/s)^n) (polynomial q ((s-1)/s) * profile s)

def Realizes (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] : Prop :=
  ∀ (N : ℕ) (hn : 0 < N), ∃ U V : Fin N → H, Rows hn U V

variable {hn : 0 < N} {U V : Fin N → H}

theorem Rows.lower (h : Rows hn U V) (q : Fin N → ℝ) :
    (q ⟨0,hn⟩)^2 ≤ gramForm (finiteGramX N) q q :=
  (h.constant q).trans_eq (h.gram q)

theorem Rows.trial (h : Rows hn U V) (q : Fin N → ℝ) :
    ∃ E : ℝ, Residual q E ∧
      E ≤ gramCost (finiteGramX N) (3 / (N:ℝ)) ⟨0,hn⟩ q := by
  obtain ⟨c, hc, he, hv⟩ := h.coeff q
  refine ⟨_, residual_of_product hn q hc he hv, ?_⟩
  have hp := row_residual_penalty hn (fun i => (q i : ℂ)) U V h.full h.finite h.tail
  rw [gramCost, ← h.gram q]
  simpa only [combine, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hp

theorem Rows.optimal (h : Rows hn U V) :
    ∃ (q : Fin N → ℝ) (E : ℝ), Residual q E ∧ E ≤ defect N := by
  have hr : 0 < 3 / (N:ℝ) := div_pos (by norm_num) (Nat.cast_pos.mpr hn)
  have he := (gram_optimizer (finiteGramX_symm N) h.lower hr).1
  obtain ⟨E, hres, hle⟩ := h.trial (gramOptimizer (finiteGramX N) (3 / (N:ℝ)) ⟨0,hn⟩)
  rw [defect, dif_pos hn]
  exact ⟨_, E, hres, hle.trans_eq he⟩

theorem Rows.interval (h : Rows hn U V) :
    (3 / (N:ℝ)) / (1 + 3 / (N:ℝ)) ≤ defect N ∧ defect N ≤ 1 := by
  have hr : 0 < 3 / (N:ℝ) := div_pos (by norm_num) (Nat.cast_pos.mpr hn)
  rw [defect, dif_pos hn]
  exact (gram_optimizer (finiteGramX_symm N) h.lower hr).2.2.2

/-- A witness in (83) takes only a finite vector and the entries in (82). -/
def trialValue {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) : ℝ :=
  gramCost (finiteGramX n) (3 / (n:ℝ)) ⟨0,hn⟩ q

def SmallTrials : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (hn : 0 < n) (q : Fin n → ℝ), trialValue hn q < ε

theorem Rows.defect_le_trial (h : Rows hn U V) (q : Fin N → ℝ) :
    defect N ≤ trialValue hn q := by
  have hr : 0 < 3 / (N:ℝ) := div_pos (by norm_num) (Nat.cast_pos.mpr hn)
  rw [defect, dif_pos hn]
  exact (gram_optimizer (finiteGramX_symm N) h.lower hr).2.1 q

theorem smallTrials_iff_smallGrams (h : Realizes H) : SmallTrials ↔ SmallGrams := by
  constructor
  · intro εq ε hε
    obtain ⟨n, hn, q, hq⟩ := εq ε hε
    obtain ⟨u, v, hv⟩ := h n hn
    exact ⟨n, hn, (hv.defect_le_trial q).trans_lt hq⟩
  · intro hs ε hε
    obtain ⟨n, hn, he⟩ := hs ε hε
    obtain ⟨u, v, hv⟩ := h n hn
    have hr : 0 < 3 / (n:ℝ) := div_pos (by norm_num) (Nat.cast_pos.mpr hn)
    rw [defect, dif_pos hn] at he
    exact ⟨n, hn, gramOptimizer (finiteGramX n) (3 / (n:ℝ)) ⟨0,hn⟩,
      (gram_optimizer (finiteGramX_symm n) hv.lower hr).1.trans_lt he⟩

/-- No minimization or convergence is needed for this implication. -/
theorem hardy_of_smallTrials (h : Realizes H) (hs : SmallTrials) : SmallHardy := by
  intro ε hε
  obtain ⟨n, hn, q, hq⟩ := hs ε hε
  obtain ⟨u, v, hu⟩ := h n hn
  obtain ⟨E, hr, he⟩ := hu.trial q
  exact ⟨n, q, E, hr, he.trans_lt hq⟩

theorem hardy_of_smallGrams (h : Realizes H) (hs : SmallGrams) : SmallHardy := by
  intro ε hε
  obtain ⟨n, hn, he⟩ := hs ε hε
  obtain ⟨u, v, hu⟩ := h n hn
  obtain ⟨q, E, hr, hq⟩ := hu.optimal
  exact ⟨n, q, E, hr, hq.trans_lt he⟩

theorem rh_of_smallGrams (h : Realizes H) (hs : SmallGrams) : _root_.RiemannHypothesis :=
  rh_of_smallHardy (hardy_of_smallGrams h hs)

end PrimeRadialHeatIsometry.PrincipalBridge

end
