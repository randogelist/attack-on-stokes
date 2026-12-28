import CanonicalURH.M149Transfer.Spine.Operator176
import CanonicalURH.M149Transfer.Spine.RootMass

/-! The numerical threshold in (176) uses the single slice at k,
whose paper level is k+1, on Grid (k+1). -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer
open Filter

namespace Blocks
variable {L : ℕ} (B : Blocks L)

def value176 (k : ℕ) (z : ℂ) : ℝ := margin z ^ (2*L) / B.kernel176 k z

def values176 (k : ℕ) : Set ℝ :=
  {x | ∃ z, Grid (k+1) z ∧ x = B.value176 k z}

def score176 (k : ℕ) : ℝ := sSup (B.values176 k)

theorem value176_cost (k : ℕ) (z : ℂ) :
    B.value176 k z = margin z ^ (2*L) * B.cost176 k (B.vector176 k z) := by
  rw [value176, B.vector176_cost, ← mul_div_assoc, mul_one]

theorem value176_bound (k : ℕ) (z : ℂ) (hz : Grid (k+1) z) :
    B.value176 k z ≤ B.cost176 k (unitPoly L) := by
  have hm : 0 ≤ margin z := le_min (abs_nonneg _) (sub_nonneg.mpr hz.1)
  have he : margin z ≤ 1 := (min_le_left _ _).trans (hz.1.trans (by norm_num))
  unfold value176
  apply (div_le_iff₀ (B.kernel176_pos k z)).mpr
  rw [mul_comm (B.cost176 k (unitPoly L))]
  exact (pow_le_one₀ hm he).trans
    (B.one_le_kernel_cost176 k z (unitPoly L) (eval_unitPoly _ _))

theorem score176_le_iff (k : ℕ) (a : ℝ) :
    B.score176 k ≤ a ↔ ∀ z, Grid (k+1) z → B.value176 k z ≤ a := by
  have hb : BddAbove (B.values176 k) := by
    refine ⟨B.cost176 k (unitPoly L), ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact B.value176_bound k z hz
  constructor
  · intro h z hz
    exact (le_csSup hb (show B.value176 k z ∈ B.values176 k from ⟨z,hz,rfl⟩)).trans h
  · intro h
    apply csSup_le
    · exact ⟨B.value176 k (1/4), 1/4, quarter_grid (k+1), rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact h z hz

/-- An arithmetic certificate at one level, allowing a different vector
at each grid point. No gluing or source law is needed for this identity. -/
theorem score176_iff_vectors (k : ℕ) :
    B.score176 k ≤ 1 ↔ ∀ z, Grid (k+1) z → ∃ q : Coeff L, peval q z = 1 ∧
      margin z ^ (2*L) * B.cost176 k q ≤ 1 := by
  rw [B.score176_le_iff]
  constructor
  · intro h z hz
    refine ⟨B.vector176 k z,B.vector176_eval k z,?_⟩
    rw [← B.value176_cost]
    exact h z hz
  · intro h z hz
    obtain ⟨q,hq,hc⟩ := h z hz
    have hm : 0 ≤ margin z := le_min (abs_nonneg _) (sub_nonneg.mpr hz.1)
    have hmin : 1 / B.kernel176 k z ≤ B.cost176 k q := by
      rw [div_le_iff₀ (B.kernel176_pos k z), mul_comm]
      exact B.one_le_kernel_cost176 k z q hq
    rw [B.value176_cost,B.vector176_cost]
    exact (mul_le_mul_of_nonneg_left hmin (pow_nonneg hm _)).trans hc

theorem score176_monic (k : ℕ) {q : Coeff L} (h : Monic67 q) :
    B.score176 k ≤ B.cost176 k q := by
  apply (B.score176_le_iff _ _).mpr
  intro z hz
  have hm : 0 ≤ margin z := le_min (abs_nonneg _) (sub_nonneg.mpr hz.1)
  unfold value176
  apply (div_le_iff₀ (B.kernel176_pos k z)).mpr
  rw [mul_comm (B.cost176 k q), Nat.mul_comm 2 L, pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hm L) (eval_lower h hz) 2).trans
    (B.eval_kernel176 k q z)

/-- The penalty absorbs at most half the budget, uniformly in the roots. -/
theorem penalty_monic176 {q : Coeff L} (h : Monic67 q) :
    penalty176 L * mass q ≤ 1/2 := by
  apply (mul_le_mul_of_nonneg_left (mass_bound176 h) (penalty176_pos L).le).trans
  unfold penalty176
  have hp : (0 : ℝ) < 18^(2*L) := by positivity
  apply le_of_eq
  field_simp <;> ring

theorem eventual176_of_monic {q : Coeff L} (h : Monic67 q)
    (hs : Tendsto (fun k => factor176 k * B.slice k q) atTop (nhds 0)) :
    ∀ᶠ k in atTop, B.score176 k ≤ 1 := by
  filter_upwards [(tendsto_order.1 hs).2 (1/2) (by norm_num)] with k hk
  have ht : factor176 k * B.slice k q < 1/2 := hk
  exact (B.score176_monic k h).trans (by
    unfold cost176
    linarith only [ht, penalty_monic176 h])

end Blocks

namespace Window

/-- Single-level CX on one row and one integer height. -/
def Transfer176 (W : Window) : Prop :=
  ∃ L, Allowed L ∧ ∀ᶠ k in atTop, (W L).score176 k ≤ 1

/-- Forward local content of BX37 with the error from (77) incorporated. -/
def Clearing176 (W : Window) : Prop :=
  ∃ L, Allowed L ∧ ∃ q : Coeff L, Monic67 q ∧
    Tendsto (fun k => factor176 k * (W L).slice k q) atTop (nhds 0)

theorem transfer176_of_clearing {W : Window} (h : W.Clearing176) : W.Transfer176 := by
  obtain ⟨L,hL,q,hq,hs⟩ := h
  exact ⟨L,hL,(W L).eventual176_of_monic hq hs⟩

theorem transfer176_explicit {W : Window} :
    W.Transfer176 ↔ ∃ L, Allowed L ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
       ∀ z, Grid (k+1) z → margin z^(2*L) ≤ (W L).kernel176 k z := by
  constructor
  · rintro ⟨L,hL,h⟩
    obtain ⟨k₀,hk⟩ := eventually_atTop.1 h
    refine ⟨L,hL,k₀,?_⟩
    intro k hkk z hz
    have hu := ((W L).score176_le_iff k 1).mp (hk k hkk) z hz
    unfold Blocks.value176 at hu
    simpa only [one_mul] using (div_le_iff₀ ((W L).kernel176_pos k z)).mp hu
  · rintro ⟨L,hL,k₀,h⟩
    refine ⟨L,hL,eventually_atTop.2 ⟨k₀,?_⟩⟩
    intro k hk
    apply ((W L).score176_le_iff k 1).mpr
    intro z hz
    unfold Blocks.value176
    exact (div_le_iff₀ ((W L).kernel176_pos k z)).mpr (by simpa only [one_mul] using h k hk z hz)

end Window
end UniversalRHTransfer
end
