import CollatzDeltaOne.Prefix
import CollatzDeltaOne.FixedCut.Spine.Two

/-! The exact criterion uses reciprocal masses. For a lower bound it
suffices to count a weighted sum at two small starting nodes. -/
namespace CollatzDeltaOne.FixedCut
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

def Reaches (f : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ t ≥ N, b - ε ≤ f t

theorem reaches_iff {f : ℕ → ℝ} {a b : ℝ} (h : Tendsto f atTop (𝓝 a)) :
    Reaches f b ↔ b ≤ a := by
  constructor
  · intro hb
    by_contra! hlt
    let ε := (b - a) / 2
    have he : 0 < ε := half_pos (sub_pos.mpr hlt)
    have ha : a < b - ε := by dsimp [ε]; linarith
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds ha))
    obtain ⟨t,ht,hu⟩ := hb ε he N
    exact (not_lt_of_ge hu) (hN t ht)
  · intro hb ε he N
    have ha := (sub_lt_self b he).trans_le hb
    obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop N).and
      (h.eventually (lt_mem_nhds ha))).exists
    exact ⟨t,ht,le_of_lt hu⟩

noncomputable def splitWeight (t : ℕ) : ℝ :=
  Inverse.atNode t 5 / 5 + Inverse.atNode t 16 / 16

theorem to_mass {b : ℝ} (h : Reaches splitWeight b) :
    Reaches Inverse.mass b := by
  intro ε he N
  obtain ⟨t,ht,hw⟩ := h ε he N
  exact ⟨2+t, ht.trans (Nat.le_add_left _ _), hw.trans (two t)⟩

/-- The two inequalities are required at the same depth. -/
theorem of_nodes {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ t ≥ N,
      c - ε ≤ Inverse.atNode t 5 ∧ c - ε ≤ Inverse.atNode t 16) :
    Reaches splitWeight (21 / 80 * c) := by
  intro ε he N
  obtain ⟨t,ht,h₅,h₁₆⟩ := h ε he N
  refine ⟨t, ht, ?_⟩
  unfold splitWeight
  linarith only [h₅,h₁₆,he]

/-- Every threshold for the fixed ordinary density has a reciprocal
layer test. In particular b = 1 tests full density. -/
theorem thresholds :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) ∧
      ∀ b : ℝ, b ≤ δ ↔ Reaches Inverse.mass (b * drift) := by
  obtain ⟨A,hm,ha,hu,ht⟩ := density_limit
  refine ⟨A / drift, div_nonneg ha drift_pos.le, hu, ht, ?_⟩
  intro b
  rw [reaches_iff hm, le_div_iff₀ drift_pos]

private theorem improve {k u d : ℝ} (hu : 0 < u)
    (h : 21 / 80 * k ≤ d * u) : 21 / 20 * (k / (4 * u)) ≤ d := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4 * u)]
  linarith only [h]

theorem improved (h : Reaches splitWeight (21 / 80 * kappa)) :
    ∃ δ : ℝ, 21 / 20 * lower ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨A,hm,_,hu,ht⟩ := density_limit
  have ha := (reaches_iff hm).mp (to_mass h)
  refine ⟨A / drift, improve (k := kappa) drift_pos ?_, hu, ht⟩
  rw [div_mul_cancel₀ _ drift_pos.ne']
  exact ha

end CollatzDeltaOne.FixedCut
