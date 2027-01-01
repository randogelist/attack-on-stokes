import CollatzDeltaOne.PrimeTransfer.Prices.Layers

/-!
Numerical specialization of the two transfers. The finite receiver
construction and the visit lower bound are explicit inputs to this
theorem. The ordinary density limit comes from Adaptive.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def reciprocal (R : Finset ℕ) : ℝ := ∑ t ∈ R, (t:ℝ)⁻¹

def cost : ℝ := 2^(753+17416) * (1.166209781 * 2^19432)
def floor : ℝ := 1.54281805 / 2^36840

theorem arithmetic :
    floor * width / 2 <
      0.13196807048 * (0.0002824420837 * 3^531 / cost) / (3*2^65) := by
  norm_num [cost, floor, width]

/-- The measured source ledger and the eventual visit inequality
are required. The conclusion uses the inclusive ordinary count. -/
theorem density {ι : Type*} (I : Finset ι) (w u v b : ι → ℝ)
    {s X H : ℝ} (hs : 0 < s) (hX : X = s*H)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hu : ∀ i ∈ I, 0 ≤ u i)
    (hv : ∀ i ∈ I, 0 < v i) (hb : ∀ i ∈ I, 1 ≤ b i * (v i)^32)
    (hH : ∑ i ∈ I, w i * v i ≤ H) (hU : X ≤ ∑ i ∈ I, w i * u i)
    (hy : 0.0002824420837 ≤ X*s^32)
    (R : Finset ℕ)
    (hrec : (∑ i ∈ I, w i * (b i * (u i)^33)) * 3^531 / cost ≤ reciprocal R)
    (hvis : ∀ᶠ t in atTop, 0.13196807048 * reciprocal R / (3*2^65) ≤ window t) :
    ∃ δ : ℝ, floor < δ ∧ δ ≤ 1 ∧
      Tendsto (fun n : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (n + 1) : ℝ) / (n:ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,_,h₁,hd⟩ := CollatzDeltaOne.Positive.Windows.Adaptive.density
  have hδ : 0 ≤ δ := ge_of_tendsto hd (Eventually.of_forall fun n => by unfold share; positivity)
  have hl := hy.trans (layers I w u v b hs hX hw hu hv hb hH hU)
  have hcost : 0 < cost := by unfold cost; positivity
  have hR : 0.0002824420837 * 3^531 / cost ≤ reciprocal R :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity)) hcost.le).trans hrec
  have hf := arithmetic.trans_le ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ) ≤ 0.13196807048))
      (by positivity : (0:ℝ) ≤ 3*2^65)).trans (of_window hd hδ hvis))
  refine ⟨δ, ?_, h₁, hd⟩
  by_contra! hle
  linarith only [hf, mul_le_mul_of_nonneg_right hle (show 0 ≤ width by unfold width; norm_num)]

#print axioms arithmetic
#print axioms density

end CollatzDeltaOne.PrimeTransfer.Prices
end
